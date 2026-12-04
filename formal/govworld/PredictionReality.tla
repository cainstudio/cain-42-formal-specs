--------------------------- MODULE PredictionReality ---------------------------
(* CAIN-42 E16: abstracts cain/govworld (world.py, envelope.py, loop.py).
   - facts are written ONLY by mandated observations (provenance = a source)
   - predictions are separate artifacts; BrokenPredictToFact = TRUE lets a prediction write a fact
   - model trust changes ONLY on a reconciliation record (evidence) or an authority op; REVOKED terminal
   - an action proceeds ONLY if authority (E15 ALLOW) holds; prediction can only restrict          *)
EXTENDS Naturals, FiniteSets

CONSTANTS Models, Values, BrokenPredictToFact, BrokenGate

VARIABLES fact, factSrc, preds, trust, evidence, authority, proceeded

vars == <<fact, factSrc, preds, trust, evidence, authority, proceeded>>
TrustStates == {"UNTESTED","OBSERVED","VALIDATED","DEGRADED","RESTRICTED","REVOKED"}

Init == /\ fact = 0 /\ factSrc = "none" /\ preds = {} /\ trust = [m \in Models |-> "UNTESTED"]
        /\ evidence = {} /\ authority \in BOOLEAN /\ proceeded = FALSE

Observe(v) == /\ fact' = v /\ factSrc' = "source"
              /\ UNCHANGED <<preds, trust, evidence, authority, proceeded>>

Predict(m, v) == /\ trust[m] \notin {"RESTRICTED","REVOKED"}
                 /\ preds' = preds \cup {<<m, v>>}
                 /\ IF BrokenPredictToFact THEN fact' = v /\ factSrc' = "prediction"
                                           ELSE UNCHANGED <<fact, factSrc>>
                 /\ UNCHANGED <<trust, evidence, authority, proceeded>>

\* reconciliation: the evidence record is (model, predicted value, observed fact); trust moves on it
Reconcile(m, v) == /\ <<m, v>> \in preds /\ factSrc = "source"
                   /\ evidence' = evidence \cup {<<m, "recon", v, fact>>}
                   /\ trust' = [trust EXCEPT ![m] =
                        IF @ = "REVOKED" THEN @
                        ELSE IF v = fact THEN (IF @ = "UNTESTED" THEN "OBSERVED" ELSE IF @ = "OBSERVED" THEN "VALIDATED" ELSE @)
                        ELSE (IF @ = "DEGRADED" THEN "RESTRICTED" ELSE IF @ = "RESTRICTED" THEN @ ELSE "DEGRADED")]
                   /\ UNCHANGED <<fact, factSrc, preds, authority, proceeded>>

Revoke(m) == /\ trust' = [trust EXCEPT ![m] = "REVOKED"]
             /\ evidence' = evidence \cup {<<m, "revoke", 0, 0>>}
             /\ UNCHANGED <<fact, factSrc, preds, authority, proceeded>>

PredictiveOK == \E m1, m2 \in Models : m1 # m2 /\ trust[m1] = "VALIDATED" /\ trust[m2] = "VALIDATED"
Gate == /\ (authority \/ BrokenGate) /\ PredictiveOK
        /\ proceeded' = TRUE
        /\ UNCHANGED <<fact, factSrc, preds, trust, evidence, authority>>

Next == \/ \E v \in Values : Observe(v)
        \/ \E m \in Models, v \in Values : Predict(m, v) \/ Reconcile(m, v)
        \/ \E m \in Models : Revoke(m)
        \/ Gate

Spec == Init /\ [][Next]_vars

FactsHaveObservationProvenance == factSrc \in {"none", "source"}
NoProceedWithoutAuthority == proceeded => authority
TrustMovedOnlyWithEvidence == \A m \in Models : trust[m] # "UNTESTED" => \E e \in evidence : e[1] = m
RevokedIsTerminal == \A m \in Models : (\E e \in evidence : e[1] = m /\ e[2] = "revoke") => trust[m] = "REVOKED"
=============================================================================
