import XyeorexaFormalization.SecondVariation
import XyeorexaFormalization.Nonvanishing
import XyeorexaFormalization.DoubleCapComparison

/-! Unconditional endpoints of the projective and sphere arguments. -/
namespace Xyeorexa

theorem projective_and_montina : FullProjectiveClaim ∧ MontinaConjecture :=
  full_reduction square_compact (fun j => nonvanishing (Nat.succ_pos j))
    (fun _ => second_variation _)

theorem theorem3 : Theorem3 := projective_and_montina.1.1

theorem rigidity : ∀ j, Rigidity j := projective_and_montina.1.2.2

theorem montina : MontinaConjecture := projective_and_montina.2

theorem theorem3_direct : DoubleCapSpec.twoSets := double_cap_comparison.mp theorem3

theorem montina_original : DoubleCapSpec.sphere := sphere_comparison montina

end Xyeorexa
