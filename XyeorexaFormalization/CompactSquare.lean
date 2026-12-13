import XyeorexaFormalization.Cutoff
import XyeorexaFormalization.FiberLaw

/-! The two-step operator of the actual Haar orthogonal-pair coupling is compact in d ≥ 3. -/
noncomputable section
open MeasureTheory
namespace Xyeorexa

theorem twoStep_radial (j : ℕ) : (twoStep (j+1)).map rayDist = rho j :=
  twoStep_radial_of_fiber j fun x p h => fiber_law x p h

theorem twoStep_density (j : ℕ) :
    twoStep (j+1) = ((μ (j+3)).prod (μ (j+3))).withDensity
      (fun z => ENNReal.ofReal (radialKernel j (rayDist z))) :=
  funk_sq_density (twoStep_radial j)

theorem square_cutoff_error (j : ℕ) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) :
    ‖(funk (j+1)).comp (funk (j+1)) - cutOperator j hδ‖ ≤ δ^(j+1) :=
  cutOperator_error (twoStep_radial j) hδ hu

theorem square_compact (j : ℕ) :
    IsCompactOperator ((funk (j+1)).comp (funk (j+1))) :=
  compact_of_radial (twoStep_radial j)

theorem incidence_compact (j : ℕ) : IsCompactOperator (funk (j+1)) :=
  funk_compact_of_square _ (square_compact j)

end Xyeorexa
