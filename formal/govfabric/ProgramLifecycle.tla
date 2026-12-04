---------------------------- MODULE ProgramLifecycle ----------------------------
(* CAIN-42 E15: governance program lifecycle + hot-swap admission semantics.
   Abstracts cain/govfabric/registry.py (status machine, k-of-n approvals, no self-approval,
   version monotonicity, rollback only to a previously ACTIVE version, revocation terminal) and
   cain/govfabric/boundary.py (an admission is only valid if the program routed at admission
   time is the program the decision was made under).  BrokenAdmit = TRUE removes that check so
   TLC can show the invariant is load-bearing.                                                  *)
EXTENDS Naturals, FiniteSets

CONSTANTS Versions,      \* e.g. {1,2,3}: program versions of ONE program_id
          Auth,          \* constitutional authorities
          Proposer,      \* proposer id (may also be an authority to test self-approval)
          K,             \* approvals required (>= 2)
          BrokenAdmit

None == 0
Statuses == {"NONE","PROPOSED","APPROVED","ACTIVE","SUPERSEDED","ROLLED_BACK","REVOKED"}

VARIABLES status, approvals, proposer, maxv, active, decided, admitted, revokedEver, everApproved

vars == <<status, approvals, proposer, maxv, active, decided, admitted, revokedEver, everApproved>>

Init == /\ status = [v \in Versions |-> "NONE"]
        /\ approvals = [v \in Versions |-> {}]
        /\ proposer = [v \in Versions |-> "none"]
        /\ maxv = 0
        /\ active = None
        /\ decided = {}
        /\ admitted = {}
        /\ revokedEver = {}
        /\ everApproved = {}

Propose(v, who) ==
    /\ status[v] = "NONE" /\ v > maxv
    /\ status' = [status EXCEPT ![v] = "PROPOSED"]
    /\ proposer' = [proposer EXCEPT ![v] = who]
    /\ maxv' = v
    /\ UNCHANGED <<approvals, active, decided, admitted, revokedEver, everApproved>>

Approve(a, v) ==
    /\ status[v] = "PROPOSED" /\ a # proposer[v] /\ a \notin approvals[v]
    /\ approvals' = [approvals EXCEPT ![v] = @ \cup {a}]
    /\ IF Cardinality(approvals[v]) + 1 >= K
          THEN /\ status' = [status EXCEPT ![v] = "APPROVED"]
               /\ everApproved' = everApproved \cup {v}
          ELSE UNCHANGED <<status, everApproved>>
    /\ UNCHANGED <<proposer, maxv, active, decided, admitted, revokedEver>>

Activate(v) ==
    /\ status[v] = "APPROVED"
    /\ active = None \/ active < v
    /\ status' = [w \in Versions |-> IF w = v THEN "ACTIVE"
                                      ELSE IF w = active THEN "SUPERSEDED" ELSE status[w]]
    /\ active' = v
    /\ UNCHANGED <<approvals, proposer, maxv, decided, admitted, revokedEver, everApproved>>

Rollback(v) ==
    /\ active # None /\ status[v] = "SUPERSEDED"
    /\ status' = [w \in Versions |-> IF w = v THEN "ACTIVE"
                                      ELSE IF w = active THEN "ROLLED_BACK" ELSE status[w]]
    /\ active' = v
    /\ UNCHANGED <<approvals, proposer, maxv, decided, admitted, revokedEver, everApproved>>

Revoke(v) ==
    /\ status[v] \notin {"NONE","REVOKED"}
    /\ status' = [status EXCEPT ![v] = "REVOKED"]
    /\ active' = IF active = v THEN None ELSE active
    /\ revokedEver' = revokedEver \cup {v}
    /\ UNCHANGED <<approvals, proposer, maxv, decided, admitted, everApproved>>

\* the engine decides under whatever program is routed (active) right now
Decide ==
    /\ active # None
    /\ decided' = decided \cup {active}
    /\ UNCHANGED <<status, approvals, proposer, maxv, active, admitted, revokedEver, everApproved>>

\* the boundary admits an authorization decided under program d; it records (d, program routed now)
Admit(d) ==
    /\ d \in decided
    /\ active # None
    /\ BrokenAdmit \/ active = d
    /\ admitted' = admitted \cup {<<d, active>>}
    /\ UNCHANGED <<status, approvals, proposer, maxv, active, decided, revokedEver, everApproved>>

Next == \/ \E v \in Versions, w \in Auth \cup {Proposer} : Propose(v, w)
        \/ \E a \in Auth, v \in Versions : Approve(a, v)
        \/ \E v \in Versions : Activate(v) \/ Rollback(v) \/ Revoke(v)
        \/ Decide
        \/ \E d \in Versions : Admit(d)

Spec == Init /\ [][Next]_vars

TypeOK == /\ status \in [Versions -> Statuses]
          /\ active \in Versions \cup {None}

AtMostOneActive == Cardinality({v \in Versions : status[v] = "ACTIVE"}) <= 1
                   /\ (active # None => status[active] = "ACTIVE")
                   /\ (active = None => \A v \in Versions : status[v] # "ACTIVE")
ActiveWasCertified == \A v \in Versions : status[v] = "ACTIVE" => v \in everApproved
QuorumBeforeActivation == \A v \in everApproved : Cardinality(approvals[v]) >= K
NoSelfApproval == \A v \in Versions : proposer[v] \notin approvals[v]
RevokedIsTerminal == \A v \in revokedEver : status[v] = "REVOKED"
AdmissionGovernedByDecisionProgram == \A x \in admitted : x[1] = x[2]
=============================================================================
