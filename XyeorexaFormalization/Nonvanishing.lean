import XyeorexaFormalization.MomentOrder
import XyeorexaFormalization.AnalyticArea

/-! At a contact, a zero gradient would force the volume to be locally constant. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Xyeorexa
open Orders HermitianAlgebra

theorem nonvanishing {n : ℕ} (hn : 0 < n) : Nonvanishing n := by
  intro h A B hc
  by_contra! hz
  have h1 (C : Set (Ray (n+2))) : AnalyticAt ℝ (massFn C) 1 :=
    massFn_analytic C (ContinuousLinearEquiv.refl ℂ (Vec (n+2)))
  have hf := delta_analytic (h1 A)
  have ho (k : ℕ) : Vanish (k+2) (delta A) := by
    induction k with
    | zero => exact delta_two hc.maximum.1 hf hz
    | succ k ih =>
      exact order_step hc.maximum.1 hf ih
        (moment_order hn (by omega) hc (h1 A) (h1 B) ih)
  exact area_not_flat A hc.maximum.1 hc.left (massFn_analytic A)
    (flat hf (fun m => lower (ho m) (by omega)))

end Xyeorexa
