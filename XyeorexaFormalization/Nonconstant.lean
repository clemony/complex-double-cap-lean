import XyeorexaFormalization.Stationary
import XyeorexaFormalization.RayOrbit
/-!
An interior set cannot have constant mass along all axial deformations.
The argument uses compact cores, Fubini and domination, without a density-point theorem.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Xyeorexa
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem radial_pos_of_ray_ne {x y : UnitVec d} (hne : ray x ≠ ray y) : 0 < radial x y := by
  rw [← orthoPart_norm]
  apply sq_pos_of_ne_zero
  rw [norm_ne_zero_iff]
  intro h
  have he : y.val = inner ℂ x.val y.val • x.val := sub_eq_zero.mp h
  have hn : ‖inner ℂ x.val y.val‖ = 1 := by simpa [norm_smul] using (congrArg norm he).symm
  exact hne (((ray_eq_iff y x).mpr ⟨_,hn,he⟩).symm)

omit [NeZero d] in
theorem axial_density_joint (t : ℝ) :
    Continuous (fun z : UnitVec d × UnitVec d => dilationDensity z.1 t z.2) := by
  refine continuous_const.div (Continuous.pow ?_ d) (fun z => pow_ne_zero _
    (dilation_pos z.1 z.2 t).ne')
  unfold dilationDenom overlap
  fun_prop

omit [NeZero d] in
theorem axial_density_nonneg (x : UnitVec d) (t : ℝ) : 0 ≤ dilationDensity x t :=
  fun y => div_nonneg (Real.exp_pos _).le (pow_nonneg (dilation_pos x y t).le _)

theorem axial_density_total (x : UnitVec d) (t : ℝ) :
    (∫ y, dilationDensity x t y ∂σ d) = 1 := by
  have he := axial_mass (univ : Set (Ray d)) MeasurableSet.univ x t
  rw [show rayTurn (axial x t) '' univ = univ from
    Set.image_univ_of_surjective (rayHomeo (axial x t)).surjective] at he
  simpa [axialArea] using he.symm

theorem axial_density_bound (x : UnitVec d) (t : ℝ) (K : Set (UnitVec d)) :
    ‖∫ z in K, dilationDensity x t z ∂σ d‖ ≤ 1 := by
  have hc : Continuous (dilationDensity x t) := by
    unfold dilationDensity dilationDenom
    exact continuous_const.div ((continuous_const.add
      (continuous_const.mul (overlap_cont x))).pow d) (fun y => pow_ne_zero _ (dilation_pos x y t).ne')
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (axial_density_nonneg x t))]
  exact (setIntegral_le_integral (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall (axial_density_nonneg x t))).trans_eq
    (axial_density_total x t)

set_option maxHeartbeats 600000 in
theorem axial_density_away (x : UnitVec d) (K : Set (UnitVec d)) (hk : IsCompact K)
    (hne : ∀ z ∈ K, ray x ≠ ray z) :
    Tendsto (fun t : ℝ => ∫ z in K, dilationDensity x (t/2) z ∂σ d) atBot (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with he | h
  · simp [he]
  obtain ⟨z,hz,hm⟩ := hk.exists_isMinOn h (radial_cont x).continuousOn
  have hp := radial_pos_of_ray_ne (hne z hz)
  have ht : Tendsto (fun t : ℝ => (σ d).real K * (Real.exp t / (radial x z)^d)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.div_const ((radial x z)^d)).const_mul ((σ d).real K)
  refine squeeze_zero (fun t => integral_nonneg (axial_density_nonneg x (t/2))) (fun t => ?_) ht
  rw [← smul_eq_mul, ← setIntegral_const]
  have hc : Continuous (dilationDensity x (t/2)) := by
    unfold dilationDensity dilationDenom
    exact continuous_const.div ((continuous_const.add
      (continuous_const.mul (overlap_cont x))).pow d) (fun y => pow_ne_zero _ (dilation_pos x y (t/2)).ne')
  apply setIntegral_mono_on (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).integrableOn (integrable_const _) hk.measurableSet
  intro y hy
  unfold dilationDensity
  rw [show 2*(t/2) = t by ring]
  apply div_le_div_of_nonneg_left (Real.exp_pos t).le (pow_pos hp _)
  apply pow_le_pow_left₀ hp.le
  apply (hm hy).trans
  have hov : 0 ≤ overlap x y := sq_nonneg _
  unfold radial dilationDenom
  nlinarith [mul_nonneg (Real.exp_pos (2*(t/2))).le hov]

/-- For any set of interior mass, some complex axial deformation changes its volume. -/
theorem axial_nonconstant (A : Set (Ray d)) (ha : MeasurableSet A)
    (hi : (μ d).real A ∈ Ioo (0:ℝ) 1) :
    ∃ z : UnitVec d, ∃ t : ℝ, axialArea A z t ≠ (μ d).real A := by
  by_contra! he
  let S := ray ⁻¹' A
  have hs : MeasurableSet S := ray_continuous.measurable ha
  have hv : 0 < (σ d).real Sᶜ := by
    rw [measureReal_compl hs, show (σ d).real S = (μ d).real A from
      (ray_preserving d).measureReal_preimage ha.nullMeasurableSet, probReal_univ]
    exact sub_pos.mpr hi.2
  apply hv.not_ge
  apply compact_test hs.compl.nullMeasurableSet le_rfl
  intro K hK hk
  let F := fun (t : ℝ) (x : UnitVec d) => ∫ z in K, dilationDensity x (t/2) z ∂σ d
  have hint (t : ℝ) : Integrable (fun p : UnitVec d × UnitVec d =>
      dilationDensity p.1 (t/2) p.2) (((σ d).restrict S).prod ((σ d).restrict K)) :=
    (axial_density_joint _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht : Tendsto (fun t : ℝ => ∫ x in S, F t x ∂σ d) atBot (𝓝 0) := by
    rw [← integral_zero (UnitVec d) ℝ (μ := (σ d).restrict S)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun t => (hint t).integral_prod_left.aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun x => axial_density_bound _ _ _)
      (integrable_const _) ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    refine axial_density_away x K hk ?_
    intro z hz heq
    exact hK hz (show ray z ∈ A by rw [← heq]; exact hx)
  have hc (t : ℝ) : (∫ x in S, F t x ∂σ d) = (σ d).real K * (μ d).real A := by
    have hswap (z x : UnitVec d) : dilationDensity x (t/2) z = dilationDensity z (t/2) x := by
      unfold dilationDensity dilationDenom overlap
      rw [norm_inner_symm]
    unfold F
    rw [integral_integral_swap (f := fun x z => dilationDensity x (t/2) z) (hint t)]
    have hz (z : UnitVec d) : (∫ x in S, dilationDensity x (t/2) z ∂σ d) = (μ d).real A := by
      simpa only [hswap z] using (show (∫ x in S, dilationDensity z (t/2) x ∂σ d) =
        (μ d).real A from he z _)
    simp_rw [hz]
    rw [setIntegral_const, smul_eq_mul]
  simp_rw [hc] at ht
  have hz := tendsto_nhds_unique ht tendsto_const_nhds
  exact le_of_eq ((mul_eq_zero.mp hz.symm).resolve_right hi.1.ne')

end Xyeorexa
