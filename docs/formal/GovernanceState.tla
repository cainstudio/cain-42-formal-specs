--------------------------- MODULE GovernanceState ---------------------------
(***************************************************************************)
(* Bounded TLA+ model of the CAIN-42 Governance State transitions.         *)
(* Checks: no commit without quorum, sequence monotonicity, epoch          *)
(* monotonicity, and strictly-increasing commit sequence.                  *)
(* This is a BOUNDED MODEL CHECK, not a proof of the Python implementation. *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS MaxSeq, MaxEpoch, Threshold
ASSUME MaxSeq \in Nat /\ MaxEpoch \in Nat /\ Threshold \in Nat

VARIABLES seq, epoch, committed

TypeOK ==
    /\ seq \in 0..MaxSeq
    /\ epoch \in 0..MaxEpoch
    /\ committed \subseteq [s: 1..MaxSeq, q: 0..3]

Init ==
    /\ seq = 0
    /\ epoch = 0
    /\ committed = {}

Propose ==
    /\ seq < MaxSeq
    /\ seq' = seq + 1
    /\ UNCHANGED <<epoch, committed>>

AdvanceEpoch ==
    /\ epoch < MaxEpoch
    /\ epoch' = epoch + 1
    /\ UNCHANGED <<seq, committed>>

(* a commit records the quorum size; the sequence must strictly increase *)
Commit(q) ==
    /\ q \in 0..3
    /\ q >= Threshold
    /\ seq > 0
    /\ \A r \in committed : r.s < seq
    /\ committed' = committed \cup {[s |-> seq, q |-> q]}
    /\ UNCHANGED <<seq, epoch>>

Stutter == UNCHANGED <<seq, epoch, committed>>

Next ==
    \/ Propose
    \/ AdvanceEpoch
    \/ \E q \in 0..3 : Commit(q)
    \/ Stutter

Spec == Init /\ [][Next]_<<seq, epoch, committed>>

SeqMonotone == [][seq' >= seq]_<<seq, epoch, committed>>
EpochMonotone == [][epoch' >= epoch /\ epoch' <= epoch + 1]_<<seq, epoch, committed>>
NoCommitWithoutQuorum == \A r \in committed : r.q >= Threshold
CommitStrictlyIncreasing == \A r1, r2 \in committed : r1 # r2 => r1.s # r2.s

=============================================================================
