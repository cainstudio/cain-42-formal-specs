---------------------------- MODULE GovernedRuntime ----------------------------
(* CAIN-42 Evolution 04: bounded model of the governed runtime.

   Two layers, checked together:
   (1) Quorum layer: N=4 replicas, f=1 Byzantine. Honest replicas vote for at most one op per height
       (the per-height lock); the Byzantine replica votes for anything. A certificate is >= 2f+1 = 3
       votes for the same op at the same height. Property: no two certificates at one height.
   (2) Lease layer: two leases L1, L2 competing for one budget (each amount 7, limit 10), with
       issue -> start -> boundary execution -> settle, plus revocation, epoch advance and expiry
       racing with every step. Only quorum-certified transitions change the lease/budget state.

   This is a BOUNDED model check of the protocol design, not a proof of the Python implementation. *)
EXTENDS Naturals, FiniteSets

CONSTANTS Replicas, Byz, Heights, Ops, Leases, Limit, Amount, MaxEpoch

VARIABLES votes, lstate, reserved, spent, executed, revoked, epoch, lepoch, execBad

vars == <<votes, lstate, reserved, spent, executed, revoked, epoch, lepoch, execBad>>
Honest == Replicas \ Byz
Quorums == {Q \in SUBSET Replicas : Cardinality(Q) >= 3}
Certified(h, o) == \E Q \in Quorums : \A r \in Q : o \in votes[h][r]
LStates == {"none", "issued", "started", "settled", "revoked", "invalid", "terminate"}

TypeOK ==
  /\ votes \in [Heights -> [Replicas -> SUBSET Ops]]
  /\ lstate \in [Leases -> LStates]
  /\ reserved \in 0..(Limit + Amount) /\ spent \in 0..(Limit + Amount)
  /\ executed \in [Leases -> 0..2]
  /\ revoked \in BOOLEAN /\ epoch \in 1..MaxEpoch /\ lepoch \in [Leases -> 0..MaxEpoch]
  /\ execBad \in BOOLEAN

Init ==
  /\ votes = [h \in Heights |-> [r \in Replicas |-> {}]]
  /\ lstate = [l \in Leases |-> "none"]
  /\ reserved = 0 /\ spent = 0
  /\ executed = [l \in Leases |-> 0]
  /\ revoked = FALSE /\ epoch = 1 /\ lepoch = [l \in Leases |-> 0]
  /\ execBad = FALSE

LeaseUnchanged == UNCHANGED <<lstate, reserved, spent, executed, revoked, epoch, lepoch, execBad>>

\* ---- quorum layer -----------------------------------------------------------------------------
HonestVote(h, r, o) ==
  /\ r \in Honest /\ votes[h][r] = {}            \* per-height lock: one vote per height, ever
  /\ votes' = [votes EXCEPT ![h][r] = {o}]
  /\ LeaseUnchanged

ByzVote(h, r, o) ==
  /\ r \in Byz
  /\ votes' = [votes EXCEPT ![h][r] = @ \cup {o}]
  /\ LeaseUnchanged

\* ---- lease layer (each transition stands for a quorum-certified op) -----------------------------
Issue(l) ==
  /\ lstate[l] = "none" /\ ~revoked
  /\ reserved + spent + Amount <= Limit          \* honest replicas refuse BUDGET_EXHAUSTED
  /\ lstate' = [lstate EXCEPT ![l] = "issued"]
  /\ reserved' = reserved + Amount
  /\ lepoch' = [lepoch EXCEPT ![l] = epoch]
  /\ UNCHANGED <<votes, spent, executed, revoked, epoch, execBad>>

Start(l) ==
  /\ lstate[l] = "issued" /\ lepoch[l] = epoch /\ ~revoked
  /\ lstate' = [lstate EXCEPT ![l] = "started"]
  /\ UNCHANGED <<votes, reserved, spent, executed, revoked, epoch, lepoch, execBad>>

\* The boundary reads fresh certified state: executes only a STARTED lease, at most once.
Execute(l) ==
  /\ lstate[l] = "started" /\ executed[l] = 0
  /\ executed' = [executed EXCEPT ![l] = 1]
  /\ execBad' = (execBad \/ revoked \/ lepoch[l] # epoch)
  /\ UNCHANGED <<votes, lstate, reserved, spent, revoked, epoch, lepoch>>

Settle(l) ==
  /\ lstate[l] \in {"started", "terminate"}
  /\ lstate' = [lstate EXCEPT ![l] = "settled"]
  /\ reserved' = reserved - Amount
  /\ spent' = spent + (IF executed[l] = 1 THEN Amount ELSE 0)
  /\ UNCHANGED <<votes, executed, revoked, epoch, lepoch, execBad>>

Invalidate(st) ==
  [l \in Leases |-> CASE lstate[l] = "issued" -> st
                      [] lstate[l] = "started" -> "terminate"
                      [] OTHER -> lstate[l]]
Refund(st) == reserved - Amount * Cardinality({l \in Leases : lstate[l] = "issued"})

Revoke ==
  /\ ~revoked
  /\ revoked' = TRUE
  /\ lstate' = Invalidate("revoked")
  /\ reserved' = Refund("revoked")
  /\ UNCHANGED <<votes, spent, executed, epoch, lepoch, execBad>>

AdvanceEpoch ==
  /\ epoch < MaxEpoch
  /\ epoch' = epoch + 1
  /\ lstate' = Invalidate("invalid")
  /\ reserved' = Refund("invalid")
  /\ UNCHANGED <<votes, spent, executed, revoked, lepoch, execBad>>

Next ==
  \/ \E h \in Heights, r \in Replicas, o \in Ops : HonestVote(h, r, o) \/ ByzVote(h, r, o)
  \/ \E l \in Leases : Issue(l) \/ Start(l) \/ Execute(l) \/ Settle(l)
  \/ Revoke \/ AdvanceEpoch

Spec == Init /\ [][Next]_vars

\* ---- properties ---------------------------------------------------------------------------------
NoFork == \A h \in Heights : \A o1, o2 \in Ops : (o1 # o2) => ~(Certified(h, o1) /\ Certified(h, o2))
ByzMinorityCannotCertify == \A h \in Heights, o \in Ops :
                               Certified(h, o) => \E r \in Honest : o \in votes[h][r]
BudgetSafe == reserved + spent <= Limit /\ reserved >= 0
ExecOnlyIfStarted == \A l \in Leases : executed[l] = 1 => lstate[l] \in {"started", "terminate", "settled"}
ExecAtMostOnce == \A l \in Leases : executed[l] <= 1
NoExecAfterRevocationOrEpoch == ~execBad
NoExecWithoutIssue == \A l \in Leases : executed[l] = 1 => lepoch[l] > 0
EpochMonotone == [][epoch' >= epoch]_vars
RevocationMonotone == [][revoked => revoked']_vars
=============================================================================
