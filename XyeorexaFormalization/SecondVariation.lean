import XyeorexaFormalization.PairedHessian
import XyeorexaFormalization.GradientAxis
import XyeorexaFormalization.CompactSquare

/-! The full Hessian test and the compactness theorem reduce the problem to nonvanishing. -/
noncomputable section
open MeasureTheory
namespace Xyeorexa
open HermitianAlgebra

theorem second_variation (n : ℕ) : SecondVariation n := by
  intro h A B hc z hz
  refine evaluation z (contact_psd hc) (grad_axis A hc.maximum.1 z hz) ?_
  rw [grad_eval B hc.maximum.2.1, stationarity n h A B hc z]

theorem reduction_nonvanishing
    (hnz : ∀ j, Nonvanishing (j+1)) : FullProjectiveClaim ∧ MontinaConjecture :=
  full_reduction square_compact hnz (fun _ => second_variation _)

end Xyeorexa
