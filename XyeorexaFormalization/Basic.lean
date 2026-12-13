import XyeorexaFormalization.OtherStatements
/-!
Independent targets for a subsequent proof comparison. This module has no
imports from the proof development. The two-set bound, its sharp examples,
and interior rigidity are separated to avoid conflating their statuses.
-/
namespace Xyeorexa

def FullProjectiveClaim : Prop :=
  Theorem3 ∧ (∀ n, SharpPair n) ∧ (∀ j, Rigidity j)

def SphereComparison : Prop := Theorem3 → MontinaConjecture

end Xyeorexa
