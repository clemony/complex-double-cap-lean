import XyeorexaFormalization.TwoStepRadial
import XyeorexaFormalization.ZonalCompactness
/-! Truncate the singular kernel explicitly. The operator error is at most δ^(d-2). -/
noncomputable section
open MeasureTheory Set Filter ShadowVerification
open scoped Topology ENNReal BoundedContinuousFunction
namespace Xyeorexa

def cutoff (j : ℕ) {δ : ℝ} (hδ : 0 < δ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => ((j:ℝ)+1)/(((j:ℝ)+2)*max s δ))
    (continuous_const.div (continuous_const.mul (continuous_id.max continuous_const))
      (fun s => ne_of_gt (mul_pos (by positivity : 0 < (j:ℝ)+2) (hδ.trans_le (le_max_right s δ)))))
    (((j:ℝ)+1)/(((j:ℝ)+2)*δ)) (by
      intro s
      have hh := hδ.trans_le (le_max_right s δ)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))

theorem cutoff_error (j : ℕ) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) :
    (∫ s, ‖radialKernel j s - cutoff j hδ s‖ ∂rho (j+1)) ≤ δ^(j+1) := by
  have hc : Integrable (cutoff j hδ) (rho (j+1)) := (cutoff j hδ).integrable (rho (j+1))
  have hk := radialKernel_integrable j
  calc
    _ ≤ ∫ s, (Iic δ).indicator (radialKernel j) s ∂rho (j+1) := by
      apply integral_mono_ae (hk.sub hc).norm (hk.indicator measurableSet_Iic)
      filter_upwards [rho_positive (j+1)] with s hs
      change ‖radialKernel j s - cutoff j hδ s‖ ≤ _
      by_cases h : s ≤ δ
      · rw [indicator_of_mem (show s ∈ Iic δ from h)]
        change ‖radialKernel j s - ((j:ℝ)+1)/(((j:ℝ)+2)*max s δ)‖ ≤ _
        rw [max_eq_right h, Real.norm_eq_abs]
        have he : ((j:ℝ)+1)/(((j:ℝ)+2)*δ) ≤ radialKernel j s := by
          rw [radialKernel, max_eq_left hs.le]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left h (by positivity))
        rw [abs_of_nonneg (sub_nonneg.mpr he)]
        exact sub_le_self _ (by positivity)
      · rw [indicator_of_notMem (show s ∉ Iic δ from h)]
        change ‖radialKernel j s - ((j:ℝ)+1)/(((j:ℝ)+2)*max s δ)‖ ≤ _
        rw [radialKernel, max_eq_left hs.le, max_eq_left (le_of_not_ge h), sub_self, norm_zero]
    _ = δ^(j+1) := by
      rw [integral_indicator measurableSet_Iic]
      have h := congrArg ENNReal.toReal (rho_Iic j ⟨hδ.le,hu⟩)
      rw [← rho_density j, withDensity_apply _ measurableSet_Iic,
        ← ofReal_integral_eq_lintegral_ofReal hk.integrableOn
          (Eventually.of_forall (radialKernel_nonneg j)),
        ENNReal.toReal_ofReal (integral_nonneg (radialKernel_nonneg _)),
        ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] at h
      exact h

def cutOperator (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :=
  ContinuousKernel.operator (μ (j+3)) (μ (j+3))
    (Zonal.continuousKernel ⟨rayDist,rayDist_cont⟩ (cutoff j hδ))

theorem cutOperator_error {j : ℕ} (h : (twoStep (j+1)).map rayDist = rho j)
    {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) :
    ‖(funk (j+1)).comp (funk (j+1)) - cutOperator j hδ‖ ≤ δ^(j+1) := by
  refine (Zonal.norm_error (μ (j+3)) ⟨rayDist,rayDist_cont⟩ (rho (j+1))
    rayDist_law ?_ _ (radialKernel_meas j) (radialKernel_nonneg j)
      (radialKernel_integrable j) _ (funk_sq_integral h) (cutoff j hδ)
        ((cutoff j hδ).integrable (rho (j+1)))).trans (cutoff_error j hδ hu)
  intro y
  change (μ (j+3)).map (fun x => rayDist (x,y)) = _
  rw [show (fun x => rayDist (x,y)) = fun x => rayDist (y,x) from funext fun x => rayDist_swap x y]
  exact rayDist_law y

theorem compact_of_radial {j : ℕ} (h : (twoStep (j+1)).map rayDist = rho j) :
    IsCompactOperator ((funk (j+1)).comp (funk (j+1))) := by
  let δ := fun r : ℕ => 1/((r:ℝ)+1)
  have hp (r : ℕ) : 0 < δ r := by unfold δ; positivity
  have hu (r : ℕ) : δ r ≤ 1 := by unfold δ; rw [div_le_iff₀ (by positivity)]; simp
  let K (r : ℕ) := cutOperator j (hp r)
  let T := (funk (j+1)).comp (funk (j+1))
  have he (r : ℕ) : ‖T - K r‖ ≤ δ r := by
    refine (cutOperator_error h (hp r) (hu r)).trans ?_
    rw [pow_succ]
    exact mul_le_of_le_one_left (hp r).le (pow_le_one₀ (hp r).le (hu r))
  have ht : Tendsto K atTop (𝓝 T) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun r => (norm_sub_rev _ _).le.trans (he r))
      tendsto_one_div_add_atTop_nhds_zero_nat
  let : IsSeparable (μ (j+3)) := isSeparable_of_sigmaFinite _
  exact isCompactOperator_of_tendsto ht (Eventually.of_forall fun _ =>
    ContinuousKernel.compact _ _ _)

end Xyeorexa
