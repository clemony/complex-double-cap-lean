import XyeorexaFormalization.CompactSquare

/-! The genuine two-step density in complex dimension three belongs to L¹ but not L². -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Xyeorexa

theorem radial_sq_diverges : ¬ Integrable (fun s => (radialKernel 0 s)^2) (rho 1) := by
  let f := fun s => (radialKernel 0 s)^2
  intro h
  change Integrable f (rho 1) at h
  have ht : Tendsto (fun r => ∫ s, (Iic r).indicator f s ∂rho 1) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← integral_zero ℝ ℝ (μ := rho 1)]
    refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖f s‖)
      (Eventually.of_forall fun r => (h.indicator measurableSet_Iic).aestronglyMeasurable)
      (Eventually.of_forall fun r => Eventually.of_forall fun s => ?_) h.norm ?_
    · by_cases hs : s ∈ Iic r <;> simp [hs]
    · filter_upwards [rho_positive 1] with s hs
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs)] with r hr
      exact (indicator_of_notMem (show s ∉ Iic r from not_le.mpr hr) f).symm
  have he : (1:ℝ)/4 ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hu
    change 0 < r at hr
    change r < 1 at hu
    calc
      (1:ℝ)/4 = ∫ s, (Iic r).indicator (fun _ => (1/(2*r))^2) s ∂rho 1 := by
        rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
          measureReal_def, rho_Iic 1 ⟨hr.le, hu.le⟩, ENNReal.toReal_ofReal (by positivity)]
        norm_num
        field_simp
        norm_num
      _ ≤ _ := by
        apply integral_mono_ae ((integrable_const _).indicator measurableSet_Iic)
          (h.indicator measurableSet_Iic)
        filter_upwards [rho_positive 1] with s hs
        by_cases hm : s ∈ Iic r
        · rw [indicator_of_mem hm, indicator_of_mem hm]
          apply pow_le_pow_left₀ (by positivity)
          simp only [radialKernel, Nat.cast_zero, zero_add, max_eq_left hs.le]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (mul_le_mul_of_nonneg_left hm (by positivity))
        · rw [indicator_of_notMem hm, indicator_of_notMem hm]
  norm_num at he

theorem dimension_three_not_L2 :
    ¬ MemLp (fun z => radialKernel 0 (rayDist z)) 2 ((μ 3).prod (μ 3)) := by
  intro h
  apply radial_sq_diverges
  rw [← rayDist_prod 1]
  exact (integrable_map_measure ((radialKernel_meas 0).pow_const 2).aestronglyMeasurable
    rayDist_cont.measurable.aemeasurable).2 h.integrable_sq

end Xyeorexa
