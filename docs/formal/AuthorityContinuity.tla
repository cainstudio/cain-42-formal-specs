--------------------------- MODULE AuthorityContinuity ---------------------------
(***************************************************************************)
(* Bounded TLA+ model of the CAIN-42 Authority Continuity Fabric.          *)
(* Checks: attenuation monotonicity (child ⊆ parent), epoch monotonicity   *)
(* (+1 only, never decreases), revocation monotonicity (never un-revokes), *)
(* and that no execution is logged while its authority is revoked or has   *)
(* empty scope. This is a BOUNDED MODEL CHECK, not a proof of the code.    *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS Authorities, Caps, MaxEpoch
ASSUME Authorities # {} /\ Caps # {} /\ MaxEpoch \in Nat

VARIABLES epoch, revoked, scope, aEpoch, execLog

ParentOf == LET root == CHOOSE a \in Authorities : TRUE
            IN [ a \in Authorities |-> IF a = root THEN "ROOT" ELSE root ]

TypeOK ==
    /\ epoch \in 0..MaxEpoch
    /\ revoked \subseteq Authorities
    /\ scope \in [Authorities -> SUBSET Caps]
    /\ aEpoch \in [Authorities -> 0..MaxEpoch]
    /\ execLog \subseteq [authority: Authorities, at_epoch: 0..MaxEpoch, revoked_at_exec: BOOLEAN]

Init ==
    /\ epoch = 0
    /\ revoked = {}
    /\ scope = [ a \in Authorities |-> IF ParentOf[a] = "ROOT" THEN Caps ELSE {} ]
    /\ aEpoch = [ a \in Authorities |-> 0 ]
    /\ execLog = {}

(* child may only add a capability its parent holds -> attenuation preserved *)
Delegate(a, c) ==
    /\ ParentOf[a] # "ROOT"
    /\ c \in Caps
    /\ c \notin scope[a]
    /\ c \in scope[ParentOf[a]]
    /\ scope' = [scope EXCEPT ![a] = @ \cup {c}]
    /\ UNCHANGED <<epoch, revoked, aEpoch, execLog>>

Revoke(a) ==
    /\ a \notin revoked
    /\ revoked' = revoked \cup {a}
    /\ UNCHANGED <<epoch, scope, aEpoch, execLog>>

AdvanceEpoch ==
    /\ epoch < MaxEpoch
    /\ epoch' = epoch + 1
    /\ UNCHANGED <<revoked, scope, aEpoch, execLog>>

(* execution requires: not revoked, authority epoch = current epoch, non-empty scope *)
Execute(a) ==
    /\ a \notin revoked
    /\ aEpoch[a] = epoch
    /\ scope[a] # {}
    /\ execLog' = execLog \cup {[authority |-> a, at_epoch |-> epoch, revoked_at_exec |-> (a \in revoked)]}
    /\ UNCHANGED <<epoch, revoked, scope, aEpoch>>

Next ==
    \/ \E a \in Authorities, c \in Caps : Delegate(a, c)
    \/ \E a \in Authorities : Revoke(a)
    \/ AdvanceEpoch
    \/ \E a \in Authorities : Execute(a)
    \/ UNCHANGED <<epoch, revoked, scope, aEpoch, execLog>>   (* stutter *)

Spec == Init /\ [][Next]_<<epoch, revoked, scope, aEpoch, execLog>>

(* ---- invariants / properties ---- *)
AttenuationInv ==
    \A a \in Authorities : ParentOf[a] # "ROOT" => scope[a] \subseteq scope[ParentOf[a]]

EpochMonotone == [][epoch' >= epoch /\ epoch' <= epoch + 1]_<<epoch, revoked, scope, aEpoch, execLog>>

RevocationMonotone == [][revoked \subseteq revoked']_<<epoch, revoked, scope, aEpoch, execLog>>

NoExecWhileRevoked ==
    \A r \in execLog : r.revoked_at_exec = FALSE

NoExecWithoutScope ==
    \A r \in execLog : scope[r.authority] # {}

=============================================================================
