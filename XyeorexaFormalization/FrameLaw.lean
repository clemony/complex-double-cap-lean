/- Unitary adaptation informed by LeanShadow, OrthogonalHaar, Apache-2.0.
   See third_party/LeanShadow for attribution and changes. -/
import XyeorexaFormalization.Rays

/-! The invariant probability law of a single column and a pair of rays. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Pointwise ENNReal
namespace Xyeorexa
variable {d : ℕ}

theorem act_continuous : Continuous (fun z : Frame d × UnitVec d => act z.1 z.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).clm_apply
    (continuous_subtype_val.comp continuous_snd)

theorem column_continuous (i : Fin d) : Continuous (@column d i) :=
  ray_continuous.comp (act_continuous.comp (continuous_id.prodMk continuous_const))

theorem pair_continuous (n : ℕ) : Continuous (pair n) :=
  (column_continuous _).prodMk (column_continuous _)

theorem act_mul (U V : Frame d) (x : UnitVec d) :
    act (U * V) x = act U (act V x) := rfl

theorem act_ortho (U : Frame d) {i j : Fin d} (h : i ≠ j) :
    inner ℂ (act U (basisPoint i)).val (act U (basisPoint j)).val = 0 := by
  have hi := (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.inner_eq_zero h
  simpa only [act, basisPoint, Unitary.inner_map_map, EuclideanSpace.basisFun_apply] using hi

/-- A singleton orthonormal family extends to a frame, over ℂ. -/
theorem frame_sends (i : Fin d) (x : UnitVec d) : ∃ V : Frame d, act V (basisPoint i) = x := by
  let v := fun _ : Fin d => x.val
  have ho : Orthonormal ℂ (({i} : Set (Fin d)).domRestrict v) := by
    refine ⟨fun _ => unit_norm x, ?_⟩
    exact fun a b h => (h (Subsingleton.elim a b)).elim
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨Unitary.linearIsometryEquiv.symm b.repr.symm, Subtype.ext ?_⟩
  exact (b.repr_symm_single i).trans (hb i (mem_singleton i))

theorem frame_permute (e : Equiv.Perm (Fin d)) :
    ∃ V : Frame d, ∀ i, act V (basisPoint i) = basisPoint (e i) := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  refine ⟨Unitary.linearIsometryEquiv.symm (b.equiv b e), fun i => Subtype.ext ?_⟩
  have h := b.equiv_apply_basis b e i
  change (b.equiv b e) (EuclideanSpace.single i 1) = EuclideanSpace.single (e i) 1
  simpa only [b, EuclideanSpace.basisFun_apply] using h

/-- Preserve the whole solid sector of a surface event, including arbitrary radii. -/
theorem σ_invariant (U : Frame d) : MeasurePreserving (act U) (σ d) (σ d) := by
  let f := Unitary.linearIsometryEquiv U
  let g : Vec d ≃ₗᵢ[ℝ] Vec d :=
    { f.toLinearEquiv.restrictScalars ℝ with norm_map' := f.norm_map }
  have hm : Measurable (act U) :=
    (act_continuous.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨hm, ?_⟩
  ext A hA
  have hc : Ioo (0 : ℝ) 1 • (Subtype.val '' (act U ⁻¹' A)) =
      g ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) := by
    ext z
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨act U x, hx, rfl⟩, (map_smul g r x.val).symm⟩
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, he⟩
      let y : UnitVec d := ⟨g.symm x.val, mem_sphere_zero_iff_norm.mpr (by simp)⟩
      have hy : act U y = x := Subtype.ext (g.apply_symm_apply x.val)
      refine ⟨r, hr, y.val, ⟨y, ?_, rfl⟩, g.injective ?_⟩
      · exact (show act U y ∈ A by rw [hy]; exact hx)
      · rw [map_smul]
        exact (congrArg (r • ·) (g.apply_symm_apply x.val)).trans he
  rw [Measure.map_apply hm hA]
  unfold σ
  dsimp only
  rw [smul_apply, smul_apply, Measure.toSphere_apply' _ (hm hA),
    Measure.toSphere_apply' _ hA, hc, g.measurePreserving.measure_preimage_emb
      g.toHomeomorph.measurableEmbedding]

variable [NeZero d]

instance haar_prob (d : ℕ) [NeZero d] : IsProbabilityMeasure (haar d) :=
  ⟨Measure.haarMeasure_self⟩

instance haar_isHaar (d : ℕ) [NeZero d] : (haar d).IsHaarMeasure := by
  unfold haar
  infer_instance

theorem right_invariance (V : Frame d) : (haar d).map (· * V) = haar d :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Double counting (U,x) with Ux in A identifies surface and orbit probabilities. -/
theorem basis_orbit_law (i : Fin d) :
    MeasurePreserving (fun U : Frame d => act U (basisPoint i)) (haar d) (σ d) := by
  let f := fun U : Frame d => act U (basisPoint i)
  have hf : Measurable f :=
    (act_continuous.comp (continuous_id.prodMk continuous_const)).measurable
  refine ⟨hf, ?_⟩
  ext A hA
  let T := {z : Frame d × UnitVec d | act z.1 z.2 ∈ A}
  have ht : MeasurableSet T := act_continuous.measurable hA
  have h₁ (U : Frame d) : σ d (Prod.mk U ⁻¹' T) = σ d A :=
    (σ_invariant U).measure_preimage hA.nullMeasurableSet
  have h₂ (x : UnitVec d) : haar d ((fun U => (U, x)) ⁻¹' T) = (haar d).map f A := by
    obtain ⟨V, rfl⟩ := frame_sends i x
    have hV : MeasurePreserving (· * V) (haar d) (haar d) :=
      ⟨(continuous_mul_const V).measurable, right_invariance V⟩
    rw [Measure.map_apply hf hA]
    exact hV.measure_preimage (hf hA).nullMeasurableSet
  have he := (Measure.prod_apply_symm (μ := haar d) (ν := σ d) ht).symm.trans
    (Measure.prod_apply ht)
  simp_rw [h₁, h₂, lintegral_const, measure_univ, mul_one] at he
  exact he

theorem column_law (i : Fin d) : MeasurePreserving (column i) (haar d) (μ d) :=
  (ray_preserving d).comp (basis_orbit_law i)

end Xyeorexa
