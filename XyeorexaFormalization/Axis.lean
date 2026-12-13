import XyeorexaFormalization.Moment
/-! The trace of the gradient and existence of a most negative direction. -/
noncomputable section
open Set MeasureTheory
namespace Xyeorexa
variable {d : ℕ} [NeZero d]

theorem moment_cont (A : Set (Ray d)) : Continuous (axisMoment A) := by
  have h : Continuous (Function.uncurry (@overlap d)) := by
    unfold Function.uncurry overlap
    fun_prop
  have hi := continuous_parametric_integral_of_continuous
    (μ := (σ d).restrict (ray ⁻¹' A)) h isCompact_univ
  simp only [Measure.restrict_univ] at hi
  exact (continuous_const.mul hi).sub continuous_const

omit [NeZero d] in
theorem sum_overlap (U : Frame d) (x : UnitVec d) :
    ∑ i, overlap (act U (basisPoint i)) x = 1 := by
  let y := act U⁻¹ x
  have hy : act U y = x := by rw [show y = act U⁻¹ x from rfl, ← act_mul, mul_inv_cancel]; rfl
  have hi (i : Fin d) : overlap (act U (basisPoint i)) x = ‖y.val i‖ ^ 2 := by
    rw [← hy]
    change ‖inner ℂ (U.val (basisPoint i).val) (U.val y.val)‖ ^ 2 = _
    rw [Unitary.inner_map_map]
    simp [basisPoint, EuclideanSpace.inner_single_left]
  simp_rw [hi]
  rw [← EuclideanSpace.norm_sq_eq, unit_norm, one_pow]

theorem moment_trace (A : Set (Ray d)) (hA : NullMeasurableSet A (μ d)) (U : Frame d) :
    ∑ i, axisMoment A (act U (basisPoint i)) = 0 := by
  have hi (i : Fin d) (_ : i ∈ Finset.univ) :
      IntegrableOn (overlap (act U (basisPoint i))) (ray ⁻¹' A) (σ d) :=
    ((overlap_cont _).integrable_of_hasCompactSupport
      (μ := σ d) (HasCompactSupport.of_compactSpace _)).integrableOn
  unfold axisMoment
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← integral_finsetSum _ hi]
  simp only [sum_overlap, setIntegral_const, (ray_preserving _).measureReal_preimage hA,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem exists_max_axis (A : Set (Ray d)) (hA : NullMeasurableSet A (μ d))
    (hne : ∃ w, axisMoment A w ≠ 0) :
    ∃ z, 0 < axisMoment A z ∧ ∀ w, axisMoment A w ≤ axisMoment A z := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn ⟨w, mem_univ w⟩
    (moment_cont A).continuousOn
  have hmax (x : UnitVec d) : axisMoment A x ≤ axisMoment A z := hz (mem_univ x)
  refine ⟨z, ?_, hmax⟩
  by_contra! h
  obtain ⟨U, hU⟩ := frame_sends (0 : Fin d) w
  have hn (i : Fin d) (_ : i ∈ Finset.univ) :
      axisMoment A (act U (basisPoint i)) ≤ 0 := (hmax _).trans h
  have hp : axisMoment A (act U (basisPoint 0)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos hn).mp (moment_trace A hA U) 0 (Finset.mem_univ _)
  exact hw (hU ▸ hp)

end Xyeorexa
