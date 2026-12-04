--------------------------- MODULE RuntimeIntegrity ---------------------------
(* CAIN-42 Evolution 05: bounded model of replica quarantine, safe rejoin, membership and
   constitutional transitions, and governance-fork detection.

   State: four replicas, one of which (Byz) may equivocate. Each honest replica holds the constitution
   hash it believes is active. A replica is ACTIVE, RESTRICTED, QUARANTINED or REJOINING.
   - Votes count toward a certificate only from ACTIVE/RESTRICTED members whose constitution equals the
     statement's constitution (votes bind the constitution hash).
   - QUARANTINE requires cryptographic proof (equivocation evidence exists) AND must leave >= 2f+1 voters.
   - RESTRICT may follow mere suspicion, but never stops the replica's votes from being checked.
   - REJOIN requires the replica to present the certified checkpoint root and the current constitution,
     and a certificate from the active members; reconnecting alone changes nothing.
   - AMEND (constitution change) requires K = 2 distinct admin approvals and a certificate.
   Bounded model check of the design, not a proof of the Python implementation. *)
EXTENDS Naturals, FiniteSets

CONSTANTS Replicas, Byz, Admins, Consts, Roots

VARIABLES status, constitution, active_const, equivocated, approvals, cert_root, claimed_root,
          certified_with, forkIncident

vars == <<status, constitution, active_const, equivocated, approvals, cert_root, claimed_root, certified_with, forkIncident>>
Honest == Replicas \ Byz
Voters == {r \in Replicas : status[r] \in {"ACTIVE", "RESTRICTED"}}
Threshold == 3

TypeOK ==
  /\ status \in [Replicas -> {"ACTIVE", "RESTRICTED", "QUARANTINED", "REJOINING"}]
  /\ constitution \in [Replicas -> Consts] /\ active_const \in Consts
  /\ equivocated \subseteq Replicas /\ approvals \subseteq Admins
  /\ cert_root \in Roots /\ claimed_root \in [Replicas -> Roots]
  /\ certified_with \in SUBSET Replicas /\ forkIncident \in BOOLEAN

Init ==
  /\ status = [r \in Replicas |-> "ACTIVE"]
  /\ constitution = [r \in Replicas |-> "c1"] /\ active_const = "c1"
  /\ equivocated = {} /\ approvals = {}
  /\ cert_root = "s1" /\ claimed_root = [r \in Replicas |-> "s1"]
  /\ certified_with = {} /\ forkIncident = FALSE

\* A certificate: >= Threshold voters agreeing on the active constitution.
Certify ==
  \E Q \in SUBSET Voters :
     /\ Cardinality(Q) >= Threshold
     /\ \A r \in Q : constitution[r] = active_const \/ r \in Byz
     /\ certified_with' = Q
     /\ cert_root' = IF cert_root = "s1" THEN "s2" ELSE "s1"
     /\ claimed_root' = [r \in Replicas |-> IF r \in Q /\ r \notin Byz THEN cert_root' ELSE claimed_root[r]]
     /\ UNCHANGED <<status, constitution, active_const, equivocated, approvals, forkIncident>>

Equivocate(r) ==
  /\ r \in Byz /\ equivocated' = equivocated \cup {r}
  /\ UNCHANGED <<status, constitution, active_const, approvals, cert_root, claimed_root, certified_with, forkIncident>>

CorruptState(r) ==            \* a Byzantine replica claims a root nobody certified
  /\ r \in Byz /\ claimed_root' = [claimed_root EXCEPT ![r] = "bad"]
  /\ UNCHANGED <<status, constitution, active_const, equivocated, approvals, cert_root, certified_with, forkIncident>>

Restrict(r) ==
  /\ status[r] = "ACTIVE" /\ claimed_root[r] # cert_root
  /\ status' = [status EXCEPT ![r] = "RESTRICTED"]
  /\ UNCHANGED <<constitution, active_const, equivocated, approvals, cert_root, claimed_root, certified_with, forkIncident>>

Quarantine(r) ==
  /\ r \in equivocated                                  \* proof required
  /\ status[r] \in {"ACTIVE", "RESTRICTED"}
  /\ Cardinality(Voters \ {r}) >= Threshold             \* never quarantine into a halt
  /\ status' = [status EXCEPT ![r] = "QUARANTINED"]
  /\ UNCHANGED <<constitution, active_const, equivocated, approvals, cert_root, claimed_root, certified_with, forkIncident>>

BeginRejoin(r) ==
  /\ status[r] = "QUARANTINED"
  /\ status' = [status EXCEPT ![r] = "REJOINING"]
  /\ UNCHANGED <<constitution, active_const, equivocated, approvals, cert_root, claimed_root, certified_with, forkIncident>>

CompleteRejoin(r) ==
  /\ status[r] = "REJOINING"
  /\ claimed_root[r] = cert_root /\ constitution[r] = active_const   \* proves checkpoint + constitution
  /\ r \notin equivocated \/ r \notin Byz                             \* confirmed equivocator stays out
  /\ Cardinality(Voters) >= Threshold                                 \* certified by active members
  /\ status' = [status EXCEPT ![r] = "ACTIVE"]
  /\ UNCHANGED <<constitution, active_const, equivocated, approvals, cert_root, claimed_root, certified_with, forkIncident>>

SyncState(r) ==               \* honest catch-up from the certified chain
  /\ r \in Honest /\ claimed_root' = [claimed_root EXCEPT ![r] = cert_root]
  /\ constitution' = [constitution EXCEPT ![r] = active_const]
  /\ UNCHANGED <<status, active_const, equivocated, approvals, cert_root, certified_with, forkIncident>>

Approve(a) ==
  /\ approvals' = approvals \cup {a}
  /\ UNCHANGED <<status, constitution, active_const, equivocated, cert_root, claimed_root, certified_with, forkIncident>>

Amend(c) ==
  /\ c # active_const /\ Cardinality(approvals) >= 2 /\ Cardinality(Voters) >= Threshold
  /\ active_const' = c /\ approvals' = {}
  /\ constitution' = [r \in Replicas |-> IF r \in Honest /\ status[r] = "ACTIVE" THEN c ELSE constitution[r]]
  /\ UNCHANGED <<status, equivocated, cert_root, claimed_root, certified_with, forkIncident>>

DetectFork ==
  /\ \E r1, r2 \in Replicas : status[r1] # "QUARANTINED" /\ status[r2] # "QUARANTINED" /\ constitution[r1] # constitution[r2]
  /\ forkIncident' = TRUE
  /\ UNCHANGED <<status, constitution, active_const, equivocated, approvals, cert_root, claimed_root, certified_with>>

Next == Certify \/ DetectFork \/ (\E r \in Replicas : Equivocate(r) \/ CorruptState(r) \/ Restrict(r) \/ Quarantine(r)
          \/ BeginRejoin(r) \/ CompleteRejoin(r) \/ SyncState(r)) \/ (\E a \in Admins : Approve(a)) \/ (\E c \in Consts : Amend(c))

Spec == Init /\ [][Next]_vars

\* -------- properties --------
HonestCertifiedOnActiveConstitution == [][(certified_with' # certified_with) => \A r \in certified_with' \cap Honest : constitution[r] = active_const]_vars
QuarantineOnlyWithProof == \A r \in Replicas : status[r] = "QUARANTINED" => r \in equivocated
NeverQuarantineIntoHalt == Cardinality(Voters) >= Threshold
CertificatesHaveHonestMajority ==
  certified_with # {} => Cardinality(certified_with \cap Honest) >= Threshold - Cardinality(Byz)
HonestStateNeverUncertified == \A r \in Honest : claimed_root[r] \in {"s1", "s2"}
NoCertifyFromQuarantined == [][(certified_with' # certified_with) => \A r \in certified_with' : status[r] \in {"ACTIVE", "RESTRICTED"}]_vars
AmendRequiresTwoApprovals == [][active_const' # active_const => Cardinality(approvals) >= 2]_vars
=============================================================================
