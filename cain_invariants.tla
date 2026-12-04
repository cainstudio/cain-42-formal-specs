-------------------------- MODULE CAINTrustInvariants --------------------------
(* CAIN Trust System - Formal Invariants *)

EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS 
    TENANTS,      \* Set of tenants
    TRUST_LEVELS,  \* Trust level values (0.0 to 1.0)
    NODES          \* Number of nodes in cluster

VARIABLES
    trustState,    \* trustState[t] = trust value for tenant t
    authority,     \* authority[t] = authority level for tenant t
    decisions,     \* decisions = set of decision IDs
    evidence,      \* evidence = set of evidence records
    nodesAlive,    \* set of alive nodes
    messages       \* messages in transit

TrustInvariant == 
    /\ \A t \in TENANTS /\ trustState[t] \in TRUST_LEVELS
    /\ \A t \in TENANTS /\ authority[t] >= 0 /\ authority[t] <= 1

AuthorityMonotonicity ==
    /\ \A t \in TENANTS /\ authority[t] >= 0
    /\ \A t1, t2 \in TENANTS /\ t1 # t2 => authority[t1] /= authority[t2]

FailClosedInvariant ==
    \A d \in decisions /\ d.decision = "DENY" => d.enforcement = "BLOCK"

TenantIsolationInvariant ==
    \A e \in evidence /\ \A e2 \in evidence /\ 
        e.tenant # e2.tenant => e.evidence_id # e2.evidence_id

ReplayProtectionInvariant ==
    \A m1, m2 \in messages /\ m1 # m2 => m1.id # m2.id

DecisionBindingInvariant ==
    \A e \in evidence /\ e.decision_id # "" /\ e.evidence_id # ""

EvidenceOrderingInvariant ==
    \A e1, e2 \in evidence /\
        e1.created_at < e2.created_at => e1.evidence_hash # e2.evidence_hash

TrustTransitionBounded ==
    \A t \in TENANTS /\ 
        LET new == trustState'[t] IN
        LET old == trustState[t] IN
        \/ new = old
        \/ new = old + 0.1
        \/ new = old - 0.1
        \/ new = old - 0.3

DistributedSafety ==
    \A n1, n2 \in nodesAlive /\
        Cardinality(nodesAlive) >= 3 =>
        \E q \in Quorum(nodesAlive) : 
            \A m1, m2 \in q : m1.trust = m2.trust

RecoverySafety ==
    \A n \notin nodesAlive /\
        Cardinality(nodesAlive) >= 2 =>
        <>(Cardinality(nodesAlive) >= 3)

Quorum(S) == S

Init ==
    /\ trustState = [t \in TENANTS |-> 0.5]
    /\ authority = [t \in TENANTS |-> 0.0]
    /\ decisions = {}
    /\ evidence = {}
    /\ nodesAlive = {1, 2, 3}
    /\ messages = {}

Next ==
    \E t \in TENANTS :
        \/ trustState' = trustState
        \/ /\ trustState'[t] \in TRUST_LEVELS
           /\ trustState'[t] >= 0 /\ trustState'[t] <= 1
    \/ \E n \in nodesAlive :
        nodesAlive' = nodesAlive \ {n}
    \/ \E n \notin nodesAlive :
        nodesAlive' = nodesAlive \cup {n}

=============================================================================
