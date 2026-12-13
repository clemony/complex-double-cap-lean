import XyeorexaFormalization.HaarMean
import XyeorexaFormalization.Stationary
import XyeorexaFormalization.SecondTest

/-! From nonlinear maximality to two-sided high order of the linearized objective. -/
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace Xyeorexa

theorem quadratic_contact {h : ℝ → ℝ} {a : ℝ} (hh : ContDiffAt ℝ 2 h a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ s in 𝓝 a,
      deriv h a * (s-a) - (h s - h a) ≤ K * (s-a)^2 := by
  let K := |deriv (deriv h) a| + 1
  let F := fun s => h s - deriv h a * (s-a) + K*(s-a)^2
  let D := fun s => deriv h s - deriv h a + K*(2*(s-a))
  have hD : deriv F =ᶠ[𝓝 a] D := by
    filter_upwards [hh.eventually (by decide)] with s hs
    have h₁ := (hs.differentiableAt (by decide)).hasDerivAt
    have h₂ := (hasDerivAt_id' s).sub_const a
    have h₃ := (h₁.sub (h₂.const_mul (deriv h a))).add ((h₂.pow 2).const_mul K)
    simpa [D, F, Pi.add_def, Pi.sub_def] using h₃.deriv
  have h0 : deriv F a = 0 := by rw [hD.eq_of_nhds]; simp [D]
  have h1 := ((hh.derivWithin (m := 1) (by decide)).differentiableAt (by decide)).hasDerivAt
  have h2 := (h1.sub_const (deriv h a)).add
    ((((hasDerivAt_id' a).sub_const a).const_mul 2).const_mul K)
  have hp : 0 < deriv (deriv F) a := by
    rw [hD.deriv_eq]
    change 0 < deriv (fun s => deriv h s - deriv h a + K * (2 * (s-a))) a
    simp only [Pi.add_def] at h2
    rw [h2.deriv]
    unfold K
    linarith [neg_le_abs (deriv (deriv h) a), abs_nonneg (deriv (deriv h) a)]
  have hc : ContinuousAt F a := by
    have := hh.continuousAt
    unfold F
    fun_prop
  refine ⟨K, by unfold K; positivity, ?_⟩
  filter_upwards [isLocalMin_of_deriv_deriv_pos hp h0 hc] with s hs
  change F a ≤ F s at hs
  simp [F] at hs
  linarith

variable {n : ℕ} {h : ℝ → ℝ} {A B : Set (Ray (n+2))}

theorem paired_gain_bound (hc : Contact n h A B) {T : EndC (n+2)} (hT : IsUnit T) :
    massFn B (dualOp T) + h (massFn A T) ≤ (μ (n+2)).real B + h ((μ (n+2)).real A) := by
  have ha := hc.maximum.1
  have hb := hc.maximum.2.1
  have he (T : EndC (n+2)) (ht : IsUnit T) (C : Set (Ray (n+2))) (hC : MeasurableSet C) :
      massFn C T = (μ (n+2)).real (rayTurn (asChange ht) '' C) := by
    simpa only [asChange_map] using massFn_apply C hC (asChange ht)
  rw [he T hT A ha, he _ (dual_unit hT) B hb]
  exact hc.maximum.2.2.2 _ _
    (rayTurn_meas _ ha).nullMeasurableSet (rayTurn_meas _ hb).nullMeasurableSet
    (pair_zero_image _ _ (inner_dual hT) hc.maximum.2.2.1)

theorem contact_order (hc : Contact n h A B)
    (hA : ContinuousAt (massFn A) 1)
    (hU : AnalyticAt ℝ (linearGain A B (deriv h ((μ (n+2)).real A))) 0)
    {m : ℕ} (hf : Vanish m (delta A)) :
    Vanish (m+m) (linearGain A B (deriv h ((μ (n+2)).real A))) := by
  obtain ⟨K,hK,hq⟩ := quadratic_contact hc.smooth
  obtain ⟨D,hD,hd⟩ := hf.exists_pos
  have ht : Tendsto (fun X : EndC (n+2) => massFn A (1+X)) (𝓝 0) (𝓝 ((μ (n+2)).real A)) := by
    rw [← massFn_one A hc.maximum.1]
    exact hA.tendsto.comp (by simpa using
      (show Continuous (fun X : EndC (n+2) => 1+X) from continuous_const.add continuous_id).tendsto 0)
  apply Orders.mean_order (haar (n+2)) conjOp 1 (C := K * D^2)
    conj_one conj_norm conj_smul conj_cont hU
    (linearGain_mean A B hc.maximum.1 hc.maximum.2.1 _)
  filter_upwards [near_unit (n+2), ht.eventually hq, hd.bound] with X hX hx hy
  have hb := paired_gain_bound hc hX
  have he : (delta A X)^2 ≤ D^2 * ‖X‖^(m+m) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hy
    rw [pow_add, ← sq, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy _
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hK.le)
  unfold linearGain delta
  linarith

end Xyeorexa
