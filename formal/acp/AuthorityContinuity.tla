-------------------------- MODULE AuthorityContinuity --------------------------
(***************************************************************************)
(* CAIN-42 Evolution 02 -- Authority Continuity Protocol, abstract model.  *)
(*                                                                         *)
(* What is modelled                                                        *)
(*   - A totally ordered log (the PBFT output). ANY transition from the    *)
(*     finite universe may be ordered next: proposers are fully            *)
(*     adversarial (Byzantine leader / clients), including widening        *)
(*     delegations, replays, executions after revocation, cross-tenant     *)
(*     requests and stale-epoch requests.                                  *)
(*   - Every honest replica applies the same deterministic Apply and       *)
(*     signs a receipt (index, outcome). Byzantine replicas sign any       *)
(*     receipt for any index and outcome.                                  *)
(*   - A client accepts (index, outcome) only with Q distinct signers.     *)
(*                                                                         *)
(* What is NOT modelled: cryptography (signatures are assumed             *)
(* unforgeable), PBFT internals (assumed to provide a total order --       *)
(* separately covered by docs/formal-verification/CAINPBFTCommitSafety),  *)
(* parameters/resources (abstracted into the action set), wall clocks.    *)
(*                                                                         *)
(* Result category: FORMALLY VERIFIED MODEL, bounded (see .cfg bounds).   *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS AuthIds, Agents, Actions, Nonces, TenantOne, Replicas, Byz, Q, MaxLog, MaxEpoch

\* Two tenants: agents in TenantOne, and everyone else.
TenantOf(g) == IF g \in TenantOne THEN "t1" ELSE "t2"

ASSUME Byz \subseteq Replicas /\ Q \in 1..Cardinality(Replicas)

Scopes == (SUBSET Actions) \ {{}}

Transitions ==
       [kind : {"grant"}, a : AuthIds, g : Agents, sc : Scopes]
  \cup [kind : {"delegate"}, a : AuthIds, p : AuthIds, g : Agents, sc : Scopes]
  \cup [kind : {"revoke"}, a : AuthIds]
  \cup [kind : {"exec"}, g : Agents, a : AuthIds, x : Actions, n : Nonces, e : 1..MaxEpoch]
  \cup [kind : {"epoch"}, inv : BOOLEAN]

VARIABLES st, len, res, execRec, revIdx, receipts, accepted, prevEpoch

vars == <<st, len, res, execRec, revIdx, receipts, accepted, prevEpoch>>

InitState == [status |-> [a \in AuthIds |-> "NONE"],
              scope  |-> [a \in AuthIds |-> {}],
              parent |-> [a \in AuthIds |-> 0],
              holder |-> [a \in AuthIds |-> CHOOSE g \in Agents : TRUE],
              aepoch |-> [a \in AuthIds |-> 1],
              epoch |-> 1, minEpoch |-> 1, used |-> {}]

RECURSIVE Valid(_, _)
Valid(s, a) == /\ s.status[a] = "ACTIVE"
               /\ s.aepoch[a] >= s.minEpoch
               /\ (s.parent[a] = 0 \/ Valid(s, s.parent[a]))

RECURSIVE Chain(_, _)
Chain(s, a) == IF s.parent[a] = 0 THEN {a} ELSE {a} \cup Chain(s, s.parent[a])

\* The deterministic ledger rule every honest replica applies.
Ok(s, t) ==
  CASE t.kind = "grant"    -> s.status[t.a] = "NONE"
    [] t.kind = "delegate" -> /\ s.status[t.a] = "NONE" /\ t.p # t.a
                              /\ Valid(s, t.p)
                              /\ t.sc \subseteq s.scope[t.p]
                              /\ TenantOf(t.g) = TenantOf(s.holder[t.p])
    [] t.kind = "revoke"   -> s.status[t.a] # "NONE"
    [] t.kind = "exec"     -> /\ Valid(s, t.a)
                              /\ s.holder[t.a] = t.g
                              /\ t.x \in s.scope[t.a]
                              /\ t.n \notin s.used
                              /\ t.e = s.epoch
    [] t.kind = "epoch"    -> s.epoch < MaxEpoch

Apply(s, t) ==
  IF ~Ok(s, t) THEN s ELSE
  CASE t.kind = "grant"    -> [s EXCEPT !.status[t.a] = "ACTIVE", !.scope[t.a] = t.sc, !.parent[t.a] = 0,
                                        !.holder[t.a] = t.g, !.aepoch[t.a] = s.epoch]
    [] t.kind = "delegate" -> [s EXCEPT !.status[t.a] = "ACTIVE", !.scope[t.a] = t.sc, !.parent[t.a] = t.p,
                                        !.holder[t.a] = t.g, !.aepoch[t.a] = s.epoch]
    [] t.kind = "revoke"   -> [s EXCEPT !.status[t.a] = "REVOKED"]
    [] t.kind = "exec"     -> [s EXCEPT !.used = s.used \cup {t.n}]
    [] t.kind = "epoch"    -> [s EXCEPT !.epoch = s.epoch + 1,
                                        !.minEpoch = IF t.inv THEN s.epoch + 1 ELSE s.minEpoch]

Init == /\ st = InitState /\ len = 0 /\ res = <<>> /\ execRec = {}
        /\ revIdx = [a \in AuthIds |-> 0] /\ receipts = {} /\ accepted = {} /\ prevEpoch = 1

\* Consensus orders an arbitrary (adversarial) transition; honest replicas apply and sign.
Order(t) ==
  /\ len < MaxLog
  /\ LET ok == Ok(st, t) IN
     /\ st' = Apply(st, t)
     /\ len' = len + 1
     /\ res' = Append(res, ok)
     /\ execRec' = IF t.kind = "exec" /\ ok
                   THEN execRec \cup {[i |-> len + 1, g |-> t.g, x |-> t.x, n |-> t.n, chain |-> Chain(st, t.a)]}
                   ELSE execRec
     /\ revIdx' = IF t.kind = "revoke" /\ ok /\ revIdx[t.a] = 0 THEN [revIdx EXCEPT ![t.a] = len + 1] ELSE revIdx
     /\ receipts' = receipts \cup {[r |-> r, i |-> len + 1, ok |-> ok] : r \in Replicas \ Byz}
     /\ prevEpoch' = st.epoch
     /\ UNCHANGED accepted

\* A Byzantine replica signs anything.
ByzSign(b, i, o) == /\ i \in 1..len /\ receipts' = receipts \cup {[r |-> b, i |-> i, ok |-> o]}
                    /\ UNCHANGED <<st, len, res, execRec, revIdx, accepted, prevEpoch>>

\* A client accepts a result only with Q distinct signers.
Accept(i, o) == /\ i \in 1..len
                /\ Cardinality({x.r : x \in {y \in receipts : y.i = i /\ y.ok = o}}) >= Q
                /\ accepted' = accepted \cup {[i |-> i, ok |-> o]}
                /\ UNCHANGED <<st, len, res, execRec, revIdx, receipts, prevEpoch>>

Next == \/ \E t \in Transitions : Order(t)
        \/ \E b \in Byz, i \in 1..MaxLog, o \in BOOLEAN : ByzSign(b, i, o)
        \/ \E i \in 1..MaxLog, o \in BOOLEAN : Accept(i, o)

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
\* INVARIANTS (TLC-checked)

TypeOK == /\ len \in 0..MaxLog /\ st.epoch \in 1..MaxEpoch /\ st.minEpoch \in 1..st.epoch

\* INV-ACP-01 attenuation: every created delegated authority is within its parent.
Attenuation == \A a \in AuthIds : (st.status[a] # "NONE" /\ st.parent[a] # 0) =>
                    st.scope[a] \subseteq st.scope[st.parent[a]]

\* INV-ACP-02 transitive attenuation along the whole chain.
ChainAttenuation == \A a \in AuthIds : st.status[a] # "NONE" =>
                    \A c \in Chain(st, a) : st.scope[a] \subseteq st.scope[c]

\* INV-ACP-03 no execution ordered after a revocation of any link of its chain.
NoExecAfterRevoke == \A e \in execRec : \A a \in e.chain : revIdx[a] = 0 \/ revIdx[a] > e.i

\* INV-ACP-04 no replay: one nonce, one execution.
NoReplay == \A e1, e2 \in execRec : e1.n = e2.n => e1 = e2

\* INV-ACP-05 tenant isolation along every executed chain.
TenantIsolation == \A e \in execRec : \A a \in e.chain : TenantOf(st.holder[a]) = TenantOf(e.g)

\* INV-ACP-06 every accepted result equals the honest deterministic result (quorum soundness with f Byzantine).
QuorumSound == \A x \in accepted : x.ok = res[x.i]

\* INV-ACP-07 no conflicting accepted results for one index.
NoConflictingAcceptance == \A x, y \in accepted : x.i = y.i => x.ok = y.ok

\* INV-ACP-08 epoch monotonicity (state form).
EpochMonotone == st.epoch >= prevEpoch

\* INV-ACP-09 executed action is inside the scope of every link of the chain.
ExecWithinChainScope == \A e \in execRec : \A a \in e.chain : e.x \in st.scope[a]

\* INV-ACP-10 revocation is permanent.
RevocationPermanent == \A a \in AuthIds : revIdx[a] # 0 => st.status[a] = "REVOKED"
=============================================================================
