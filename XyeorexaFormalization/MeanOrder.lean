import XyeorexaFormalization.Orders
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Upgrade a one-sided order bound using a zero mean on isometric orbits. -/
noncomputable section
open Asymptotics MeasureTheory Filter Set
open scoped Topology
namespace Xyeorexa.Orders
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G]

theorem homogeneous_vanish {n : ℕ} {b : E → ℝ} {C : ℝ}
    (h : ∀ᶠ x in 𝓝 (0:E), b x ≤ C * ‖x‖^(n+1))
    (hs : ∀ (t : ℝ), 0 < t → ∀ x, b (t • x) = t^n * b x) (x : E) :
    b x ≤ 0 := by
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (show Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 ((0:ℝ) • x)) from
        ((continuous_id (X := ℝ)).smul (continuous_const (y := x))).continuousAt))
  have hu : Tendsto (fun t : ℝ => C * t * ‖x‖^(n+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (tendsto_id (α := ℝ) (x := 𝓝 0))).const_mul C).mul_const (‖x‖^(n+1))
  apply ge_of_tendsto hu
  filter_upwards [ht.eventually h, self_mem_nhdsWithin] with t hb ht'
  have hpos : 0 < t := ht'
  rw [hs t hpos, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_pow, pow_succ t n] at hb
  apply le_of_mul_le_mul_left _ (pow_pos hpos n)
  exact hb.trans_eq (by ring)

variable (m : Measure G) [IsProbabilityMeasure m] [m.IsOpenPosMeasure]
    (R : G → E → E) (e : G)

theorem mean_order {f : E → ℝ} {k : ℕ} {C : ℝ}
    (hid : ∀ x, R e x = x) (hn : ∀ g x, ‖R g x‖ = ‖x‖)
    (hs : ∀ g (t : ℝ) x, R g (t • x) = t • R g x)
    (hc : ∀ x, Continuous (fun g => R g x))
    (hf : AnalyticAt ℝ f 0)
    (hav : ∀ᶠ x in 𝓝 (0:E), Integrable (fun g => f (R g x)) m ∧ (∫ g, f (R g x) ∂m) = 0)
    (hb : ∀ᶠ x in 𝓝 (0:E), f x ≤ C * ‖x‖^k) : Vanish k f := by
  obtain ⟨p,hp⟩ := hf
  refine of_coeff hp ?_
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi x
    let P : E → ℝ := fun y => p i (fun _ => y)
    have hr := hp.isBigO_sub_partialSum_pow (i+1)
    rw [sum_single p i (fun j hj => ih j hj (hj.trans hi))] at hr
    simp only [zero_add] at hr
    obtain ⟨D,hD,hd⟩ := hr.exists_pos
    have hu : ∀ᶠ y in 𝓝 (0:E), ‖P y‖ + f y ≤ (D+2*|C|)*‖y‖^(i+1) := by
      filter_upwards [hb, hd.bound, Metric.ball_mem_nhds (0:E) zero_lt_one] with y hy hh hy'
      rw [Real.norm_eq_abs (‖y‖^(i+1)), abs_of_nonneg (by positivity)] at hh
      have hl : f y ≤ |C| * ‖y‖^(i+1) :=
        hy.trans (mul_le_mul (le_abs_self C)
          (pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.mp hy').le hi)
          (by positivity) (abs_nonneg _))
      have hh' : ‖f y - P y‖ ≤ D*‖y‖^(i+1) := hh
      rw [Real.norm_eq_abs] at hh' ⊢
      rcases le_total 0 (P y) with hy0|hy0
      · rw [abs_of_nonneg hy0]; linarith [(abs_le.mp hh').1]
      · rw [abs_of_nonpos hy0]; linarith [(abs_le.mp hh').2, show 0 ≤ |C| * ‖y‖^(i+1) by positivity]
    let b := fun y => ∫ g, ‖P (R g y)‖ ∂m
    have hcont (y : E) : Continuous (fun g => ‖P (R g y)‖) :=
      ((p i).cont.comp (continuous_pi fun _ => hc y)).norm
    have hbound : ∀ᶠ y in 𝓝 (0:E), b y ≤ (D+2*|C|)*‖y‖^(i+1) := by
      obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp hu
      filter_upwards [Metric.ball_mem_nhds (0:E) hδ, hav] with y hy hmean
      have hmono : ∀ g, ‖P (R g y)‖ + f (R g y) ≤ (D+2*|C|)*‖y‖^(i+1) := by
        intro g
        have h1 := he (y := R g y) (by
          rw [dist_zero_right, hn]
          exact mem_ball_zero_iff.mp hy)
        rwa [hn] at h1
      have hint := (hcont y).integrable_of_hasCompactSupport (μ := m)
        (HasCompactSupport.of_compactSpace _)
      have ht := integral_mono (hint.add hmean.1) (integrable_const _) hmono
      simp only [Pi.add_apply] at ht
      rw [integral_add hint hmean.1, hmean.2, add_zero, integral_const] at ht
      simpa [b] using ht
    have hscale (t : ℝ) (ht : 0 < t) (y : E) : b (t • y) = t^i * b y := by
      unfold b P
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun g => ?_
      simp only [hs, (p i).map_smul_univ (fun _ => t), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, norm_smul, norm_pow, Real.norm_eq_abs t, abs_of_pos ht]
    by_contra hne
    have hne' : ‖P (R e x)‖ ≠ 0 := by rw [hid]; exact norm_ne_zero_iff.mpr hne
    exact (homogeneous_vanish hbound hscale x).not_gt
      ((hcont x).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (HasCompactSupport.of_compactSpace _) (fun _ => norm_nonneg _) hne')

end Xyeorexa.Orders
