import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic
/-!
# Order estimates at the zero operator
Diagonal vanishing need not imply the vanishing of a nonsymmetric multilinear
coefficient. We discard invisible coefficients before differentiating the series.
-/
noncomputable section
open Asymptotics Filter
open scoped Topology ENNReal
namespace Xyeorexa
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Vanish (m : ℕ) (f : E → F) : Prop :=
  f =O[𝓝 (0:E)] fun x => ‖x‖^m

namespace Orders
variable {f : E → F} {p : FormalMultilinearSeries ℝ E F} {m k : ℕ}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem lower (h : Vanish m f) (hk : k ≤ m) : Vanish k f := by
  apply h.trans
  apply IsBigO.of_bound 1
  filter_upwards [Metric.ball_mem_nhds (0:E) zero_lt_one] with x hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.mp hx).le hk

theorem sum_single (p : FormalMultilinearSeries ℝ E F) (k : ℕ)
    (hz : ∀ i < k, ∀ x : E, p i (fun _ => x) = 0) :
    p.partialSum (k+1) = fun y => p k fun _ => y := by
  funext z
  refine Finset.sum_eq_single _ (fun b hb hnb => ?_) fun hn => ?_
  · exact hz b ((Finset.mem_range_succ_iff.mp hb).lt_of_ne hnb) z
  · exact False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_self k)))

theorem coeff_zero (hp : HasFPowerSeriesAt f p 0) (h : Vanish m f) :
    ∀ i < m, ∀ x : E, p i (fun _ => x) = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hr := hp.isBigO_sub_partialSum_pow (i+1)
    rw [sum_single p i (fun j hj => ih j hj (hj.trans hi))] at hr
    simp only [zero_add] at hr
    have hh : Vanish (i+1) (fun x => p i (fun _ => x)) := by
      simpa only [sub_sub_cancel] using (lower h hi).sub hr
    exact hh.continuousMultilinearMap_apply_eq_zero

theorem of_coeff (hp : HasFPowerSeriesAt f p 0)
    (h : ∀ i < m, ∀ x : E, p i (fun _ => x) = 0) : Vanish m f := by
  have he : p.partialSum m = 0 := by
    funext x
    exact Finset.sum_eq_zero fun i hi => h i (Finset.mem_range.mp hi) x
  simpa only [he, zero_add, Pi.zero_apply, sub_zero] using hp.isBigO_sub_partialSum_pow m

theorem remove_low (hf : AnalyticAt ℝ f 0) (h : Vanish m f) :
    ∃ q : FormalMultilinearSeries ℝ E F, HasFPowerSeriesAt f q 0 ∧ ∀ i < m, q i = 0 := by
  obtain ⟨p,r,hp⟩ := hf
  let q : FormalMultilinearSeries ℝ E F := fun i => if i < m then 0 else p i
  have hq : p.radius ≤ q.radius := FormalMultilinearSeries.radius_le_of_le (fun i => by
    by_cases hi : i < m <;> simp [q,hi])
  refine ⟨q, ⟨r, hp.r_le.trans hq, hp.r_pos, ?_⟩, fun i hi => ite_eq_left hi⟩
  intro x hx
  have he : (fun i => q i (fun _ => x)) = fun i => p i (fun _ => x) := by
    funext i
    by_cases hi : i < m
    · simp [q, hi, coeff_zero hp.hasFPowerSeriesAt h i hi]
    · simp [q, hi]
  rw [he]
  exact hp.hasSum hx

theorem derivative [CompleteSpace F] (hf : AnalyticAt ℝ f 0) (h : Vanish (m+1) f) :
    Vanish m (fderiv ℝ f) := by
  obtain ⟨q,⟨r,hq⟩,hz⟩ := remove_low hf h
  apply of_coeff hq.fderiv.hasFPowerSeriesAt
  intro i hi x
  rw [q.derivSeries_eq_zero (hz (i+1) (by omega))]
  rfl

theorem raise [CompleteSpace F] (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hd : ∀ v : E, Vanish m (fun x => fderiv ℝ f x v)) : Vanish (m+1) f := by
  obtain ⟨p,r,hp⟩ := hf
  apply of_coeff hp.hasFPowerSeriesAt
  intro i hi x
  cases i with
  | zero =>
    have he := hp.hasFPowerSeriesAt.coeff_zero
    exact (he _).trans hz
  | succ j =>
    let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F x
    have he := coeff_zero (ev.comp_hasFPowerSeriesOnBall hp.fderiv).hasFPowerSeriesAt
      (hd x) j (by omega) x
    change p.derivSeries j (fun _ => x) x = 0 at he
    rw [p.derivSeries_apply_diag j x] at he
    rw [← Nat.cast_smul_eq_nsmul ℝ] at he
    exact (smul_eq_zero.mp he).resolve_left (by positivity)

theorem flat (hf : AnalyticAt ℝ f 0) (h : ∀ m, Vanish m f) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨p,r,hp⟩ := hf
  filter_upwards [Metric.eball_mem_nhds (0:E) hp.r_pos] with x hx
  have he := hp.hasSum hx
  simp only [zero_add, show (fun i => p i (fun _ => x)) = (fun _ => 0) from
    funext fun i => coeff_zero hp.hasFPowerSeriesAt (h (i+1)) i (by omega) x] at he
  exact he.unique hasSum_zero

end Orders
end Xyeorexa
