import XyeorexaFormalization.Orders
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Iterated derivatives along the left action in the coordinates X ↦ 1 + X. -/
noncomputable section
open Asymptotics Filter NormedSpace
open scoped Topology
namespace Xyeorexa
namespace Orders
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    {f : E → ℝ} {m : ℕ} {X : E}

def along (f : E → ℝ) (Y X : E) : ℝ := fderiv ℝ f X (Y * (1+X))

theorem along_analytic (hf : AnalyticAt ℝ f X) (Y : E) : AnalyticAt ℝ (along f Y) X := by
  have ha : AnalyticAt ℝ (fun x : E => Y * (1+x)) X :=
    analyticAt_const.mul (analyticAt_const.add analyticAt_id)
  exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).analyticAt_bilinear _).comp
    (hf.fderiv.prod ha)

theorem along_order (hf : AnalyticAt ℝ f 0) (h : Vanish (m+1) f) (Y : E) :
    Vanish m (along f Y) := by
  refine IsBigO.trans ?_ (derivative hf h)
  apply IsBigO.of_bound (‖Y‖ * (‖(1:E)‖ + 1))
  filter_upwards [Metric.ball_mem_nhds (0:E) zero_lt_one] with x hx
  rw [mul_comm]
  exact ((fderiv ℝ f x).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (by gcongr; exact (mem_ball_zero_iff.mp hx).le))
        (norm_nonneg Y))) (norm_nonneg _))

theorem one_order (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) : Vanish 1 f := by
  obtain ⟨p,hp⟩ := hf
  apply of_coeff hp
  intro i hi x
  obtain rfl : i = 0 := by omega
  exact (hp.coeff_zero _).trans hz

theorem raise_moving (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (h : Vanish (m+1) f)
    (hd : ∀ Y, Vanish (m+1) (along f Y)) : Vanish (m+2) f := by
  apply raise hf hz
  intro Y
  have he : Vanish (m+1) (fun x => fderiv ℝ f x (Y*x)) := by
    obtain ⟨C,hC,hb⟩ := (derivative hf h).exists_pos
    apply IsBigO.of_bound (C*‖Y‖)
    filter_upwards [hb.bound] with x hx
    simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hx ⊢
    refine ((fderiv ℝ f x).le_opNorm _).trans ?_
    calc
      _ ≤ C * ‖x‖^m * (‖Y‖*‖x‖) := mul_le_mul hx (norm_mul_le _ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  simpa only [along, mul_add, mul_one, map_add, add_sub_cancel_right] using (hd Y).sub he

theorem two_order (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hd : ∀ Y, along f Y 0 = 0) : Vanish 2 f :=
  raise_moving (m := 0) hf hz (one_order hf hz)
    (fun Y => one_order (along_analytic hf Y) (hd Y))

variable [CompleteSpace E]

def orbit (Y X : E) (t : ℝ) := exp (t • Y) * (1+X) - 1

omit [CompleteSpace E] in
@[simp] theorem orbit_zero (Y X : E) : orbit Y X 0 = X := by simp [orbit]

theorem orbit_deriv (Y X : E) (t : ℝ) :
    HasDerivAt (orbit Y X) (Y * (1 + orbit Y X t)) t := by
  have he : 1 + orbit Y X t = exp (t • Y) * (1+X) := by
    rw [orbit, add_comm, sub_add_cancel]
  rw [he, ← mul_assoc]
  exact
    ((hasDerivAt_exp_smul_const' Y t).mul_const (1+X)).sub_const 1

theorem orbit_first (hf : AnalyticAt ℝ f X) (Y : E) :
    deriv (f ∘ orbit Y X) 0 = along f Y X := by
  have ha : AnalyticAt ℝ f (orbit Y X 0) := by simpa
  simpa only [orbit_zero, along] using
    (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (orbit_deriv Y X 0)).deriv

theorem orbit_second (hf : AnalyticAt ℝ f X) (Y : E) :
    deriv (deriv (f ∘ orbit Y X)) 0 = along (along f Y) Y X := by
  have he : deriv (f ∘ orbit Y X) =ᶠ[𝓝 0] (along f Y ∘ orbit Y X) := by
    have ht : Tendsto (orbit Y X) (𝓝 0) (𝓝 X) := by
      simpa only [orbit_zero] using (orbit_deriv Y X 0).continuousAt.tendsto
    filter_upwards [ht.eventually hf.eventually_analyticAt] with t ht'
    exact (ht'.differentiableAt.hasFDerivAt.comp_hasDerivAt t (orbit_deriv Y X t)).deriv
  exact he.deriv_eq.trans (orbit_first (along_analytic hf Y) Y)

end Orders
end Xyeorexa
