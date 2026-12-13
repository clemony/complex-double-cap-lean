import XyeorexaFormalization.GramLaw
import XyeorexaFormalization.RadialDensity
/-! The scalar radial statistic is a complete invariant of ordered pairs of complex rays. -/
noncomputable section
open Set MeasureTheory
namespace Xyeorexa
variable {d n : ℕ}

instance rayCompact (d : ℕ) : CompactSpace (Ray d) :=
  isCompact_iff_compactSpace.mp (isCompact_range (continuous_subtype_val.comp ray_continuous))

def rotateRay (U : Frame d) (x : Ray d) := ray (act U (ray_surjective x).choose)

@[simp] theorem rotateRay_ray (U : Frame d) (x : UnitVec d) :
    rotateRay U (ray x) = ray (act U x) := by
  obtain ⟨c, hc, he⟩ := (ray_eq_iff _ _).mp (ray_surjective (ray x)).choose_spec
  exact (ray_eq_iff _ _).mpr ⟨c, hc, by simp only [act, he, map_smul]⟩

theorem rotateRay_cont [NeZero d] :
    Continuous (fun z : Frame d × Ray d => rotateRay z.1 z.2) := by
  have hq : Topology.IsQuotientMap (Prod.map (id : Frame d → _) (@ray d)) :=
    .of_surjective_continuous (Function.Surjective.prodMap Function.surjective_id ray_surjective)
      (continuous_id.prodMap ray_continuous)
  rw [hq.continuous_iff]
  change Continuous (fun z : Frame d × UnitVec d => rotateRay z.1 (ray z.2))
  simp only [rotateRay_ray]
  exact ray_continuous.comp act_continuous

theorem rotateRay_preserving [NeZero d] (U : Frame d) :
    MeasurePreserving (rotateRay U) (μ d) (μ d) := by
  have hm : Measurable (rotateRay U) := by
    have he : Continuous (fun z : Ray d => (U,z)) := continuous_const.prodMk continuous_id
    exact ((rotateRay_cont (d := d)).comp he).measurable
  refine ⟨hm, ?_⟩
  rw [μ, Measure.map_map hm ray_continuous.measurable,
    show rotateRay U ∘ ray = ray ∘ act U from funext (rotateRay_ray U),
    ← Measure.map_map ray_continuous.measurable (σ_invariant U).measurable, (σ_invariant U).map_eq]

theorem rotateRay_mul (U V : Frame d) (x : Ray d) :
    rotateRay (U * V) x = rotateRay U (rotateRay V x) := by
  obtain ⟨z,rfl⟩ := ray_surjective x
  simp only [rotateRay_ray, act_mul]

def rayDist (z : Ray d × Ray d) :=
  radial (ray_surjective z.1).choose (ray_surjective z.2).choose

theorem radial_swap (x y : UnitVec d) : radial x y = radial y x := by
  unfold radial overlap
  rw [norm_inner_symm]

@[simp] theorem rayDist_ray (x y : UnitVec d) : rayDist (ray x,ray y) = radial x y := by
  have h (u v : UnitVec d) : radial u (ray_surjective (ray v)).choose = radial u v := by
    unfold radial
    rw [overlap_phase u (ray_surjective _).choose_spec]
  unfold rayDist
  rw [h, radial_swap, h, radial_swap]

theorem rayDist_cont : Continuous (@rayDist d) := by
  have hq : Topology.IsQuotientMap (Prod.map (@ray d) (@ray d)) :=
    .of_surjective_continuous (Function.Surjective.prodMap ray_surjective ray_surjective)
      (ray_continuous.prodMap ray_continuous)
  rw [hq.continuous_iff, show rayDist ∘ Prod.map (@ray d) ray =
    fun z => radial z.1 z.2 from funext (fun _ => rayDist_ray _ _)]
  unfold radial overlap
  fun_prop

theorem rayDist_swap (x y : Ray d) : rayDist (x,y) = rayDist (y,x) := radial_swap _ _

theorem rayDist_invariant (U : Frame d) (z : Ray d × Ray d) :
    rayDist (rotateRay U z.1, rotateRay U z.2) = rayDist z := by
  rcases z with ⟨a,b⟩
  obtain ⟨x,rfl⟩ := ray_surjective a
  obtain ⟨y,rfl⟩ := ray_surjective b
  simp only [rotateRay_ray, rayDist_ray, radial, overlap, act, Unitary.inner_map_map]

theorem rayDist_law (x : Ray (n+2)) :
    (μ (n+2)).map (fun y => rayDist (x,y)) = rho n := by
  obtain ⟨x,rfl⟩ := ray_surjective x
  have hm : Measurable (fun y => rayDist (ray x,y)) :=
    (rayDist_cont (d := n+2)).measurable.comp ((measurable_const (a := ray x)).prodMk measurable_id)
  rw [μ, Measure.map_map hm ray_continuous.measurable]
  simp only [Function.comp_def, rayDist_ray]
  exact radial_law x

theorem orthoPart_norm (x y : UnitVec d) : ‖orthoPart x y.val‖ ^ 2 = radial x y := by
  have h : inner ℂ (orthoPart x y.val) (inner ℂ x.val y.val • x.val) = 0 := by
    have h0 : inner ℂ x.val (orthoPart x y.val) = 0 := by
      simp [orthoPart]
    rw [inner_smul_right, mul_eq_zero]
    right
    rw [← inner_conj_symm, h0, map_zero]
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [show orthoPart x y.val + inner ℂ x.val y.val • x.val = y.val by
    simp [orthoPart], unit_norm, norm_smul, unit_norm, mul_one] at he
  unfold radial overlap
  nlinarith

private theorem direct_restore (x : UnitVec d) (v : Vec d) :
    ‖v‖ • (directUnit x v).val = v := by
  by_cases hv : v = 0
  · simp [hv]
  rw [directUnit_val _ _ hv, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv)]

theorem frame_sends_pair (a b x y : UnitVec (n+2))
    (h : inner ℂ a.val b.val = inner ℂ x.val y.val) :
    ∃ U : Frame (n+2), act U a = x ∧ act U b = y := by
  have hn : ‖orthoPart a b.val‖ = ‖orthoPart x y.val‖ := by
    have hs : ‖orthoPart a b.val‖ ^ 2 = ‖orthoPart x y.val‖ ^ 2 := by
      rw [orthoPart_norm, orthoPart_norm, radial, radial, overlap, overlap, h]
    nlinarith [norm_nonneg (orthoPart a b.val), norm_nonneg (orthoPart x y.val)]
  suffices hu : ∃ U : Frame (n+2), act U a = x ∧
      U.val (orthoPart a b.val) = orthoPart x y.val by
    obtain ⟨U, ha, hu⟩ := hu
    have he : U.val a.val = x.val := congrArg Subtype.val ha
    rw [orthoPart, orthoPart, map_sub, map_smul, he, h] at hu
    exact ⟨U,ha,Subtype.ext (sub_left_inj.mp hu)⟩
  by_cases hz : orthoPart a b.val = 0
  · have hw : orthoPart x y.val = 0 := norm_eq_zero.mp (by rw [← hn, hz, norm_zero])
    obtain ⟨A,hA⟩ := frame_sends 0 a
    obtain ⟨X,hX⟩ := frame_sends 0 x
    exact ⟨X*A⁻¹, by rw [← hA, ← act_mul, mul_assoc, inv_mul_cancel, mul_one, hX],
      by rw [hz, hw, map_zero]⟩
  have hw : orthoPart x y.val ≠ 0 := norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr hz)
  obtain ⟨A,hA,hB⟩ := frame_sends_orthogonal_pair _ _ (gram_orthogonal a b hz)
  obtain ⟨X,hX,hY⟩ := frame_sends_orthogonal_pair _ _ (gram_orthogonal x y hw)
  have hit (i : Fin (n+2)) : act (X*A⁻¹) (act A (basisPoint i)) = act X (basisPoint i) := by
    rw [← act_mul, mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨X*A⁻¹, by rw [← hA, hit, hX], ?_⟩
  let U := X*A⁻¹
  calc
    _ = U.val (‖orthoPart a b.val‖ • (act A (basisPoint 1)).val) := by
      rw [hB, direct_restore]
    _ = ‖orthoPart x y.val‖ • (act X (basisPoint 1)).val := by
      rw [hn]
      refine ((U.val.restrictScalars ℝ).map_smul _ _).trans ?_
      exact congrArg (fun z : UnitVec (n+2) => ‖orthoPart x y.val‖ • z.val) (hit 1)
    _ = _ := by rw [hY, direct_restore]

theorem rayDist_orbit (z w : Ray (n+2) × Ray (n+2)) (he : rayDist z = rayDist w) :
    ∃ U : Frame (n+2), (rotateRay U z.1, rotateRay U z.2) = w := by
  rcases z with ⟨a,b⟩
  rcases w with ⟨x,y⟩
  obtain ⟨a,rfl⟩ := ray_surjective a
  obtain ⟨b,rfl⟩ := ray_surjective b
  obtain ⟨x,rfl⟩ := ray_surjective x
  obtain ⟨y,rfl⟩ := ray_surjective y
  simp only [rayDist_ray, radial, overlap] at he
  let s := inner ℂ a.val b.val
  let t := inner ℂ x.val y.val
  have hn : ‖s‖ = ‖t‖ := by
    change 1-‖s‖^2 = 1-‖t‖^2 at he
    nlinarith [norm_nonneg s, norm_nonneg t]
  have h : ∃ c : ℂ, ‖c‖ = 1 ∧ s = c*t := by
    by_cases ht : t = 0
    · exact ⟨1, norm_one, by rw [norm_eq_zero.mp (hn.trans (by rw [ht, norm_zero])), ht, mul_zero]⟩
    exact ⟨s/t, by rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr ht)], (div_mul_cancel₀ s ht).symm⟩
  obtain ⟨c,hc,h⟩ := h
  let y' : UnitVec (n+2) := ⟨c • y.val, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_smul, hc, unit_norm, mul_one])⟩
  obtain ⟨U,ha,hb⟩ := frame_sends_pair a b x y' (by
    change s = inner ℂ x.val (c • y.val)
    rw [inner_smul_right]; exact h)
  have hy : ray y' = ray y := (ray_eq_iff _ _).mpr ⟨c,hc,rfl⟩
  exact ⟨U, by simp only [rotateRay_ray, ha, hb, hy]⟩

end Xyeorexa
