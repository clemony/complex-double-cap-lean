import XyeorexaFormalization.Moment
import XyeorexaFormalization.ClosedCaps

/-! The distribution of s = 1 − |⟨x,y⟩|² and the change of dimension.
The inverse weight is used only off a null set. No L² estimate is needed. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Xyeorexa
variable {d n : ℕ}

def radial (x y : UnitVec d) : ℝ := 1 - overlap x y

theorem radial_cont (x : UnitVec d) : Continuous (radial x) :=
  continuous_const.sub (overlap_cont x)

theorem radial_mem (x y : UnitVec d) : radial x y ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (overlap_le _ _), sub_le_self _ (sq_nonneg _)⟩

def rho (n : ℕ) : Measure ℝ := (σ (n+2)).map (radial (basisPoint 0))

instance rho_probability (n : ℕ) : IsProbabilityMeasure (rho n) :=
  ⟨by rw [rho, Measure.map_apply (radial_cont _).measurable MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem radial_law (x : UnitVec (n+2)) : (σ (n+2)).map (radial x) = rho n := by
  obtain ⟨U, rfl⟩ := frame_sends 0 x
  conv_lhs => arg 2; rw [← (σ_invariant U).map_eq]
  rw [Measure.map_map (radial_cont _).measurable (σ_invariant U).measurable]
  unfold rho
  congr 1
  funext y
  simp only [Function.comp_apply, radial, overlap_coordinate]
  simp [overlap, basisPoint, EuclideanSpace.inner_single_left]

theorem rho_Iic (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    rho n (Iic r) = ENNReal.ofReal (r^(n+1)) := by
  let x : UnitVec (n+2) := basisPoint 0
  have he : ray ⁻¹' closedRayCap x r = radial x ⁻¹' Iic r := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      change 1-r ≤ overlap x z at hz
      change 1-overlap x y ≤ r
      rw [overlap_phase x hzy] at hz
      linarith
    · intro hy
      change 1-overlap x y ≤ r at hy
      exact ⟨y, show 1-r ≤ overlap x y by linarith, rfl⟩
  have hs : MeasurableSet (closedRayCap x r) := by
    have hc : IsClosed (closedRayCap x r) := by
      rw [← quotient_ray.isClosed_preimage, he]
      exact isClosed_Iic.preimage (radial_cont _)
    exact hc.measurableSet
  rw [← closed_cap_mass (cap_distribution n) x hr, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), μ, Measure.map_apply ray_continuous.measurable hs,
    he, rho, Measure.map_apply (radial_cont _).measurable measurableSet_Iic]

theorem rho_positive (n : ℕ) : ∀ᵐ s ∂rho n, 0 < s := by
  rw [ae_iff]
  simp only [not_lt]
  change rho n (Iic 0) = 0
  simp [rho_Iic n (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))]

theorem rho_bounded (n : ℕ) : ∀ᵐ s ∂rho n, s ≤ 1 :=
  (ae_map_iff (radial_cont _).measurable.aemeasurable measurableSet_Iic).mpr
    (Eventually.of_forall fun x => (radial_mem _ x).2)

theorem rho_first (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ∫ s in Iic r, s ∂rho n = r^(n+2) - r^(n+2)/((n:ℝ)+2) := by
  let x : UnitVec (n+2) := basisPoint 0
  have hi : Integrable (fun s : ℝ => s) (rho n) := by
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (radial_cont x).measurable.aemeasurable).mpr
      ((radial_cont x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have h : (∫ s in Iic r, r-s ∂rho n) = r^(n+2)/((n:ℝ)+2) := by
    rw [← integral_excess (cap_distribution n) x hr, ← integral_indicator measurableSet_Iic,
      rho, integral_map (radial_cont _).measurable.aemeasurable
        (show Measurable ((Iic r).indicator (fun s => r-s)) from
          (measurable_const.sub measurable_id).indicator measurableSet_Iic).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (Iic r).indicator _ (radial x y) = _
    simp only [indicator, excess, mem_Iic, radial]
    split <;> rename_i h
    · rw [max_eq_left (by linarith : 0 ≤ overlap x y - (1-r))]; ring
    · rw [max_eq_right (by linarith : overlap x y - (1-r) ≤ 0)]
  rw [integral_sub (integrable_const _) hi.integrableOn, setIntegral_const, smul_eq_mul,
    measureReal_def, rho_Iic n hr, ENNReal.toReal_ofReal (pow_nonneg hr.1 _),
    ← pow_succ] at h
  linarith

private def bias (n : ℕ) (s : ℝ) := ((n:ℝ)+2)/((n:ℝ)+1)*s

private theorem bias_meas (n : ℕ) : Measurable (bias n) :=
  measurable_const.mul measurable_id

private theorem bias_cdf (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ((rho n).withDensity (fun s => ENNReal.ofReal (bias n s))) (Iic r) =
      rho (n+1) (Iic r) := by
  have hi : Integrable (fun s : ℝ => s) (rho n) := by
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (radial_cont (basisPoint (0 : Fin (n+2)))).measurable.aemeasurable).mpr
      ((radial_cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hb : Integrable (bias n) (rho n) := hi.const_mul _
  have hp : 0 ≤ᵐ[rho n] bias n := by
    filter_upwards [rho_positive n] with s hs
    change 0 ≤ ((n:ℝ)+2)/((n:ℝ)+1)*s
    positivity
  rw [withDensity_apply _ measurableSet_Iic, ← ofReal_integral_eq_lintegral_ofReal
    hb.integrableOn (ae_restrict_of_ae hp), rho_Iic _ hr]
  congr 1
  unfold bias
  rw [integral_const_mul, rho_first _ hr]
  field_simp
  ring

private theorem rho_bias (n : ℕ) : rho (n+1) =
    (rho n).withDensity (fun s => ENNReal.ofReal (bias n s)) := by
  apply Measure.ext_of_Iic
  intro a
  by_cases ha : a < 0
  · have h : rho n (Iic a) = 0 :=
      measure_mono_null (Iic_subset_Iic.mpr ha.le) (by
        simp [rho_Iic n (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))])
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_eq_zero.mpr h, lintegral_zero_measure]
    exact measure_mono_null (Iic_subset_Iic.mpr ha.le) (by
      simp [rho_Iic (n+1) (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))])
  by_cases hb : a ≤ 1
  · exact (bias_cdf n ⟨le_of_not_gt ha, hb⟩).symm
  have he (k : ℕ) : Iic a =ᵐ[rho k] Iic (1:ℝ) := by
    filter_upwards [rho_bounded k] with s hs
    exact iff_of_true (hs.trans (le_of_not_ge hb)) hs
  rw [measure_congr (he (n+1)), measure_congr
    (withDensity_absolutelyContinuous _ _ |>.ae_le (he n))]
  exact (bias_cdf n (right_mem_Icc.mpr zero_le_one)).symm

def radialKernel (n : ℕ) (s : ℝ) := ((n:ℝ)+1)/(((n:ℝ)+2)*max s 0)

theorem radialKernel_meas (n : ℕ) : Measurable (radialKernel n) :=
  measurable_const.div (measurable_const.mul (measurable_id.max measurable_const))

theorem radialKernel_nonneg (n : ℕ) (s : ℝ) : 0 ≤ radialKernel n s := by
  unfold radialKernel
  positivity

theorem rho_density (n : ℕ) :
    (rho (n+1)).withDensity (fun s => ENNReal.ofReal (radialKernel n s)) = rho n := by
  rw [rho_bias, ← withDensity_mul _ (bias_meas n).ennreal_ofReal (radialKernel_meas n).ennreal_ofReal]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [rho_positive n] with s hs
  simp only [Pi.mul_apply, Pi.one_apply, bias, radialKernel, max_eq_left hs.le]
  rw [← ENNReal.ofReal_mul (by positivity), show ((n:ℝ)+2)/((n:ℝ)+1)*s *
    (((n:ℝ)+1)/(((n:ℝ)+2)*s)) = 1 by field_simp, ENNReal.ofReal_one]

theorem radialKernel_integrable (n : ℕ) : Integrable (radialKernel n) (rho (n+1)) := by
  refine ⟨(radialKernel_meas n).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (radialKernel_nonneg n))).mpr ?_⟩
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, rho_density, measure_univ]
  exact ENNReal.one_lt_top

end Xyeorexa
