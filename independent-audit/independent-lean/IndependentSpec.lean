import XyeorexaFormalization

/-!
# Auditor-authored restatements (independent of the project's specification files)

The *statements* `MontinaRaw` and `TwoSetRaw` below are written from the primary
sources (Montina, PRA 84, 060303(R) / arXiv:1110.5944, Conjecture 2; Xyeoréxa v1.2,
§05, Theorem 3) using only Mathlib primitives. They do not mention `σ`, `μ`, `ν`,
`Ray`, `UnitVec`, `Frame`, `haar`, `Avoids`, `TwoSet` or `Montina`.

Conventions deliberately chosen to be *convention-free*:
* surface measure: for an **arbitrary** additive Haar measure `ℓ` on `ℂ^N`
  (viewed as a real vector space), the normalized surface measure of `M ⊆ S^{2N-1}`
  is `ℓ((0,1)·M) / ℓ(ball 0 1)` (the cone construction). Any normalization of
  Lebesgue measure gives the same ratio, so nothing hinges on Mathlib's choice.
* Haar measure on `U(N)`: **any** left-invariant probability measure on Mathlib's
  `Matrix.unitaryGroup`, with its Borel σ-algebra.
* sets of rays: **raw** measurable sets of `N × N` complex matrices; a unit vector `x`
  belongs to the ray-set `A` iff its projector `x x*` lies in `A`.
* orthogonality: the Hermitian inner product of `EuclideanSpace ℂ (Fin N)`.

Only the *proofs* below use project lemmas (which are themselves kernel-checked).
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal ComplexOrder

noncomputable section
namespace Audit

abbrev V (N : ℕ) := EuclideanSpace ℂ (Fin N)

/-- Montina's Conjecture 2 (supremum attained by the complex double cap), N ≥ 1. -/
def MontinaRaw : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ ℓ : Measure (V N), ℓ.IsAddHaarMeasure →
    (∀ M : Set (V N), MeasurableSet M → M ⊆ sphere 0 1 →
        (∀ x ∈ M, ∀ y ∈ M, inner ℂ x y ≠ (0:ℂ)) →
        ℓ (Ioo (0:ℝ) 1 • M) ≤ ENNReal.ofReal ((1/2:ℝ)^(N-1)) * ℓ (ball 0 1)) ∧
    ∀ s : V N, ‖s‖ = 1 →
      MeasurableSet {x : V N | ‖x‖ = 1 ∧ (1/2:ℝ) < ‖inner ℂ s x‖^2} ∧
      (∀ x ∈ {x : V N | ‖x‖ = 1 ∧ (1/2:ℝ) < ‖inner ℂ s x‖^2},
        ∀ y ∈ {x : V N | ‖x‖ = 1 ∧ (1/2:ℝ) < ‖inner ℂ s x‖^2}, inner ℂ x y ≠ (0:ℂ)) ∧
      ℓ (Ioo (0:ℝ) 1 • {x : V N | ‖x‖ = 1 ∧ (1/2:ℝ) < ‖inner ℂ s x‖^2})
        = ENNReal.ofReal ((1/2:ℝ)^(N-1)) * ℓ (ball 0 1)

/-- The rank-one projector `x x*`, as a raw function `Fin d → Fin d → ℂ`. -/
def proj {d : ℕ} (x : V d) : Fin d → Fin d → ℂ := fun i j => x i * star (x j)

instance unitaryMeas (d : ℕ) : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
instance unitaryBorel (d : ℕ) : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩

/-- Column `i` of a unitary matrix, as a vector of `ℂ^d`. -/
def col {d : ℕ} (i : Fin d) (U : Matrix.unitaryGroup (Fin d) ℂ) : V d :=
  WithLp.toLp 2 (fun j => (U : Matrix (Fin d) (Fin d) ℂ) j i)

/-- Theorem 3 of Xyeoréxa v1.2 in dimension `d = n + 2`, with exponent `1/(d-1)`:
incidence is the probability that the first two columns of a Haar unitary land in
`A` and `B` respectively. -/
def TwoSetRaw : Prop :=
  ∀ n : ℕ, ∀ ℓ : Measure (V (n+2)), ℓ.IsAddHaarMeasure →
  ∀ η : Measure (Matrix.unitaryGroup (Fin (n+2)) ℂ), IsProbabilityMeasure η →
    η.IsMulLeftInvariant →
  ∀ A B : Set (Fin (n+2) → Fin (n+2) → ℂ), MeasurableSet A → MeasurableSet B →
    η {U | proj (col 0 U) ∈ A ∧ proj (col 1 U) ∈ B} = 0 →
    (ℓ (Ioo (0:ℝ) 1 • {x : V (n+2) | ‖x‖ = 1 ∧ proj x ∈ A}) / ℓ (ball 0 1)).toReal
        ^ (1 / (((n+2 : ℕ) : ℝ) - 1)) +
    (ℓ (Ioo (0:ℝ) 1 • {x : V (n+2) | ‖x‖ = 1 ∧ proj x ∈ B}) / ℓ (ball 0 1)).toReal
        ^ (1 / (((n+2 : ℕ) : ℝ) - 1)) ≤ 1

/-! ## Proofs from the project's results -/

open Xyeorexa

theorem nontrivial_V {N : ℕ} (hN : 1 ≤ N) : Nontrivial (V N) := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, ?_⟩⟩
  intro h
  have := congrArg (fun v : V N => v ⟨0, by omega⟩) h
  simp at this

/-- Key bridge: for *every* Haar measure `ℓ`, the project's `σ` is the cone ratio. -/
theorem cone_eq {N : ℕ} (hN : 1 ≤ N) (ℓ : Measure (V N)) [ℓ.IsAddHaarMeasure]
    {s : Set (UnitVec N)} (hs : MeasurableSet s) :
    ℓ (Ioo (0:ℝ) 1 • ((↑) '' s : Set (V N))) = σ N s * ℓ (ball 0 1) := by
  haveI := nontrivial_V hN
  have hℓ : ℓ = ℓ.addHaarScalarFactor volume • (volume : Measure (V N)) :=
    Measure.isAddLeftInvariant_eq_smul ℓ volume
  set c := ℓ.addHaarScalarFactor volume
  have h1 := (volume : Measure (V N)).toSphere_apply' hs
  have h2 := (volume : Measure (V N)).toSphere_apply_univ
  have hd0 : (Module.finrank ℝ (V N) : ℝ≥0∞) ≠ 0 := by
    simp [Module.finrank_pos.ne']
  have hdt : (Module.finrank ℝ (V N) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hb0 : (volume : Measure (V N)) (ball 0 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hbt : (volume : Measure (V N)) (ball 0 1) ≠ ∞ := measure_ball_lt_top.ne
  simp only [σ, smul_apply, smul_eq_mul]
  rw [h1, h2, hℓ]
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.mul_inv (Or.inl hd0) (Or.inl hdt)]
  set D := (Module.finrank ℝ (V N) : ℝ≥0∞)
  set b := (volume : Measure (V N)) (ball 0 1)
  set v := (volume : Measure (V N)) (Ioo (0:ℝ) 1 • ((↑) '' s : Set (V N)))
  calc (c : ℝ≥0∞) * v = (D⁻¹ * D) * (b⁻¹ * b) * ((c : ℝ≥0∞) * v) := by
        rw [ENNReal.inv_mul_cancel hd0 hdt, ENNReal.inv_mul_cancel hb0 hbt, one_mul, one_mul]
    _ = D⁻¹ * b⁻¹ * (D * v) * ((c : ℝ≥0∞) * b) := by ring

theorem sigma_ne_top {N : ℕ} (hN : 1 ≤ N) (s : Set (UnitVec N)) : σ N s ≠ ∞ := by
  haveI : NeZero N := ⟨by omega⟩
  exact measure_ne_top _ _

theorem montinaRaw : MontinaRaw := by
  intro N hN ℓ hℓ
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hk : k + 1 - 1 = k := by omega
  refine ⟨fun M hM hMs hav => ?_, fun s hs => ?_⟩
  · set t : Set (UnitVec (k+1)) := Subtype.val ⁻¹' M
    have ht : MeasurableSet t := measurable_subtype_coe hM
    have himg : ((↑) '' t : Set (V (k+1))) = M := by
      rw [Subtype.image_preimage_coe]; exact inter_eq_right.mpr hMs
    have hav' : Avoids t := fun x hx y hy => hav x hx y hy
    have hb := (Xyeorexa.montina k).2 ⟨t, ht.nullMeasurableSet, hav', rfl⟩
    rw [← himg, cone_eq hN ℓ ht, hk]
    gcongr
    exact (ENNReal.le_ofReal_iff_toReal_le (sigma_ne_top hN t) (by positivity)).mpr hb
  · set z : UnitVec (k+1) := ⟨s, mem_sphere_zero_iff_norm.mpr hs⟩
    obtain ⟨hopen, havoid, -, hval⟩ := Xyeorexa.montina_original (k+1) hN z
    set C' : Set (UnitVec (k+1)) := {x | (1:ℝ)/2 < ‖inner ℂ z.val x.val‖^2}
    have himg : ((↑) '' C' : Set (V (k+1))) =
        {x : V (k+1) | ‖x‖ = 1 ∧ (1/2:ℝ) < ‖inner ℂ s x‖^2} := by
      ext x
      simp only [C', z, mem_image, mem_setOf_eq, Subtype.exists, mem_sphere_zero_iff_norm,
        exists_and_right, exists_eq_right]
      norm_num
    rw [← himg]
    refine ⟨isClosed_sphere.measurableSet.subtype_image hopen.measurableSet, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact havoid x hx y hy
    · rw [hk] at hval
      rw [cone_eq hN ℓ hopen.measurableSet, hk, ← hval, measureReal_def,
        ENNReal.ofReal_toReal (sigma_ne_top hN _)]

/-! ### The unitary-group bridge -/

section Bridge
variable {d : ℕ}

/-- Mathlib's star-algebra isomorphism between matrices and operators on `ℂ^d`. -/
abbrev TE (d : ℕ) : Matrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ] (V d →L[ℂ] V d) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)

/-- Mathlib's matrix unitary group, mapped to unitary operators on `ℂ^d`. -/
def Φ (U : Matrix.unitaryGroup (Fin d) ℂ) : Frame d :=
  ⟨TE d (U : Matrix (Fin d) (Fin d) ℂ), Unitary.map_mem (TE d) U.2⟩

theorem Φ_mul (U W : Matrix.unitaryGroup (Fin d) ℂ) : Φ (U * W) = Φ U * Φ W :=
  Subtype.ext (map_mul (TE d) _ _)

def Φlin : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (V d →L[ℂ] V d) where
  toFun A := TE d A
  map_add' := map_add _
  map_smul' := map_smul _

theorem Φ_continuous : Continuous (@Φ d) :=
  ((Φlin (d := d)).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _

theorem Φ_surjective : Function.Surjective (@Φ d) := by
  intro W
  refine ⟨⟨(TE d).symm W.1, Unitary.map_mem (TE d).symm W.2⟩, ?_⟩
  exact Subtype.ext (StarAlgEquiv.apply_symm_apply _ _)

theorem Φ_col (U : Matrix.unitaryGroup (Fin d) ℂ) (i : Fin d) :
    (act (Φ U) (basisPoint i)).val = col i U := by
  change TE d (U : Matrix (Fin d) (Fin d) ℂ) (WithLp.toLp 2 (Pi.single i 1)) = _
  rw [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one]
  rfl

/-- Any left-invariant probability measure on the matrix unitary group pushes forward
to the project's `haar`. -/
theorem map_Φ [NeZero d] (η : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure η]
    [η.IsMulLeftInvariant] : η.map Φ = haar d := by
  have hm : Measurable (@Φ d) := Φ_continuous.measurable
  haveI : (η.map Φ).IsMulLeftInvariant :=
    isMulLeftInvariant_map ⟨Φ, Φ_mul⟩ hm Φ_surjective
  have h := Measure.isMulLeftInvariant_eq_smul (η.map Φ) (haar d)
  have hc : (η.map Φ).haarScalarFactor (haar d) = 1 := by
    have hu := congrArg (fun m : Measure (Frame d) => m univ) h
    simp only [smul_apply, measure_univ] at hu
    have hu' : (((η.map Φ).haarScalarFactor (haar d) : ℝ≥0∞)) = 1 := by
      simpa [ENNReal.smul_def] using hu.symm
    exact_mod_cast hu'
  rw [h, hc, one_smul]

end Bridge

theorem mass_bridge {d : ℕ} (hd : 1 ≤ d) (ℓ : Measure (V d)) [ℓ.IsAddHaarMeasure]
    (T : Set (Fin d → Fin d → ℂ)) (hT : MeasurableSet T) :
    (ℓ (Ioo (0:ℝ) 1 • {x : V d | ‖x‖ = 1 ∧ proj x ∈ T}) / ℓ (ball 0 1)).toReal
      = (μ d).real (Subtype.val ⁻¹' T) := by
  have hT' : MeasurableSet (@ray d ⁻¹' (Subtype.val ⁻¹' T)) :=
    ray_continuous.measurable (measurable_subtype_coe hT)
  have himg : ((↑) '' (@ray d ⁻¹' (Subtype.val ⁻¹' T)) : Set (V d)) =
      {x : V d | ‖x‖ = 1 ∧ proj x ∈ T} := by
    ext x
    simp only [mem_image, mem_preimage, mem_setOf_eq, Subtype.exists,
      mem_sphere_zero_iff_norm, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  have hb0 : ℓ (ball 0 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hbt : ℓ (ball 0 1) ≠ ∞ := measure_ball_lt_top.ne
  rw [← himg, cone_eq hd ℓ hT', ENNReal.mul_div_cancel_right hb0 hbt, μ,
    measureReal_def, Measure.map_apply ray_continuous.measurable (measurable_subtype_coe hT)]

theorem incidence_bridge (n : ℕ) (η : Measure (Matrix.unitaryGroup (Fin (n+2)) ℂ))
    [IsProbabilityMeasure η] [η.IsMulLeftInvariant]
    (A B : Set (Fin (n+2) → Fin (n+2) → ℂ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hz : η {U | proj (col 0 U) ∈ A ∧ proj (col 1 U) ∈ B} = 0) :
    ν n ((Subtype.val ⁻¹' A : Set (Ray (n+2))) ×ˢ (Subtype.val ⁻¹' B : Set (Ray (n+2)))) = 0 := by
  have hA' : MeasurableSet (Subtype.val ⁻¹' A : Set (Ray (n+2))) := measurable_subtype_coe hA
  have hB' : MeasurableSet (Subtype.val ⁻¹' B : Set (Ray (n+2))) := measurable_subtype_coe hB
  rw [← haar_event hA'.nullMeasurableSet hB'.nullMeasurableSet, ← map_Φ η]
  have he : (⟨1, by omega⟩ : Fin (n+2)) = 1 := by ext; simp
  have hmeasE : MeasurableSet {U : Frame (n+2) |
      ray (act U (basisPoint ⟨0, by omega⟩)) ∈ (Subtype.val ⁻¹' A : Set (Ray (n+2))) ∧
      ray (act U (basisPoint ⟨1, by omega⟩)) ∈ (Subtype.val ⁻¹' B : Set (Ray (n+2)))} :=
    ((column_continuous _).measurable hA').inter ((column_continuous _).measurable hB')
  rw [Measure.map_apply Φ_continuous.measurable hmeasE]
  convert hz using 2
  ext U
  simp only [mem_preimage, mem_setOf_eq, he]
  rw [← Φ_col U 0, ← Φ_col U 1]
  rfl

theorem twoSetRaw : TwoSetRaw := by
  intro n ℓ hℓ η hη hinv A B hA hB hz
  have h3 := Xyeorexa.theorem3 n _ _ (measurable_subtype_coe hA).nullMeasurableSet
    (measurable_subtype_coe hB).nullMeasurableSet (incidence_bridge n η A B hA hB hz)
  have hx : (1 : ℝ) / (((n+2 : ℕ) : ℝ) - 1) = 1 / ((n : ℝ) + 1) := by push_cast; ring_nf
  rw [mass_bridge (by omega) ℓ A hA, mass_bridge (by omega) ℓ B hB, hx]
  exact h3

/-- Interior rigidity (manuscript p. 8, d ≥ 3), stated with the same raw conventions:
equality forces both sets to be complementary caps about one axis, up to null sets
for the normalized surface measure. -/
def RigidityRaw : Prop :=
  ∀ j : ℕ, ∀ ℓ : Measure (V (j+3)), ℓ.IsAddHaarMeasure →
  ∀ η : Measure (Matrix.unitaryGroup (Fin (j+3)) ℂ), IsProbabilityMeasure η →
    η.IsMulLeftInvariant →
  ∀ A B : Set (Fin (j+3) → Fin (j+3) → ℂ), MeasurableSet A → MeasurableSet B →
    η {U | proj (col 0 U) ∈ A ∧ proj (col 1 U) ∈ B} = 0 →
    (ℓ (Ioo (0:ℝ) 1 • {x : V (j+3) | ‖x‖ = 1 ∧ proj x ∈ A}) / ℓ (ball 0 1)).toReal
      ∈ Ioo (0:ℝ) 1 →
    (ℓ (Ioo (0:ℝ) 1 • {x : V (j+3) | ‖x‖ = 1 ∧ proj x ∈ B}) / ℓ (ball 0 1)).toReal
      ∈ Ioo (0:ℝ) 1 →
    (ℓ (Ioo (0:ℝ) 1 • {x : V (j+3) | ‖x‖ = 1 ∧ proj x ∈ A}) / ℓ (ball 0 1)).toReal
        ^ (1 / (((j+3 : ℕ) : ℝ) - 1)) +
    (ℓ (Ioo (0:ℝ) 1 • {x : V (j+3) | ‖x‖ = 1 ∧ proj x ∈ B}) / ℓ (ball 0 1)).toReal
        ^ (1 / (((j+3 : ℕ) : ℝ) - 1)) = 1 →
    ∃ z : V (j+3), ‖z‖ = 1 ∧ ∃ r ∈ Ioo (0:ℝ) 1,
      ℓ (Ioo (0:ℝ) 1 • symmDiff {x : V (j+3) | ‖x‖ = 1 ∧ proj x ∈ A}
          {x : V (j+3) | ‖x‖ = 1 ∧ 1 - r < ‖inner ℂ z x‖^2}) = 0 ∧
      ℓ (Ioo (0:ℝ) 1 • symmDiff {x : V (j+3) | ‖x‖ = 1 ∧ proj x ∈ B}
          {x : V (j+3) | ‖x‖ = 1 ∧ r < ‖inner ℂ z x‖^2}) = 0

/-- Pulling a project cap back to the sphere: caps are phase invariant. -/
theorem ray_preimage_cap {d : ℕ} (z : UnitVec d) (r : ℝ) :
    @ray d ⁻¹' rayCap z r = {x | 1 - r < ‖inner ℂ z.val x.val‖ ^ 2} := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨c, hc, he⟩ := (ray_eq_iff y x).mp hyx
    change 1 - r < ‖inner ℂ z.val y.val‖ ^ 2 at hy
    change 1 - r < ‖inner ℂ z.val x.val‖ ^ 2
    rwa [he, inner_smul_right, norm_mul, hc, one_mul] at hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem null_bridge {d : ℕ} (hd : 1 ≤ d) (ℓ : Measure (V d)) [ℓ.IsAddHaarMeasure]
    (A R : Set (Ray d)) (hA : MeasurableSet A) (hR : MeasurableSet R)
    (hae : A =ᵐ[μ d] R) :
    ℓ (Ioo (0:ℝ) 1 • symmDiff ((↑) '' (@ray d ⁻¹' A) : Set (V d)) ((↑) '' (@ray d ⁻¹' R))) = 0 := by
  have hs : MeasurableSet (@ray d ⁻¹' symmDiff A R) :=
    ray_continuous.measurable (hA.symmDiff hR)
  have h0 : μ d (symmDiff A R) = 0 := measure_symmDiff_eq_zero_iff.mpr hae
  rw [μ, Measure.map_apply ray_continuous.measurable (hA.symmDiff hR)] at h0
  rw [← image_symmDiff Subtype.val_injective, ← preimage_symmDiff, cone_eq hd ℓ hs, h0, zero_mul]

theorem rigidityRaw : RigidityRaw := by
  intro j ℓ hℓ η hη hinv A B hA hB hz ha hb he
  have hd : 1 ≤ j + 3 := by omega
  rw [mass_bridge hd ℓ A hA] at ha
  rw [mass_bridge hd ℓ B hB] at hb
  have hx : (1 : ℝ) / (((j+3 : ℕ) : ℝ) - 1) = 1 / ((j : ℝ) + 2) := by push_cast; ring_nf
  rw [mass_bridge hd ℓ A hA, mass_bridge hd ℓ B hB, hx] at he
  have hA' : MeasurableSet (Subtype.val ⁻¹' A : Set (Ray (j+3))) := measurable_subtype_coe hA
  have hB' : MeasurableSet (Subtype.val ⁻¹' B : Set (Ray (j+3))) := measurable_subtype_coe hB
  obtain ⟨z, r, hr, hAe, hBe⟩ := Xyeorexa.rigidity j _ _ hA'.nullMeasurableSet
    hB'.nullMeasurableSet (incidence_bridge (j+1) η A B hA hB hz) ha hb he
  have hopen := fun (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) => (sharp_pair (j+1) z s hs).1
  have hR1 := (hopen r ⟨hr.1.le, hr.2.le⟩).measurableSet
  have hR2 := (hopen (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).measurableSet
  have himgA : ∀ T : Set (Fin (j+3) → Fin (j+3) → ℂ),
      ((↑) '' (@ray (j+3) ⁻¹' (Subtype.val ⁻¹' T)) : Set (V (j+3))) =
        {x : V (j+3) | ‖x‖ = 1 ∧ proj x ∈ T} := by
    intro T
    ext x
    simp only [mem_image, mem_preimage, mem_setOf_eq, Subtype.exists,
      mem_sphere_zero_iff_norm, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  have himgC : ∀ s : ℝ, ((↑) '' (@ray (j+3) ⁻¹' rayCap z s) : Set (V (j+3))) =
      {x : V (j+3) | ‖x‖ = 1 ∧ 1 - s < ‖inner ℂ z.val x‖^2} := by
    intro s
    rw [ray_preimage_cap]
    ext x
    simp only [mem_image, mem_setOf_eq, Subtype.exists, mem_sphere_zero_iff_norm,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  refine ⟨z.val, mem_sphere_zero_iff_norm.mp z.2, r, hr, ?_, ?_⟩
  · have h := null_bridge hd ℓ _ _ hA' hR1 hAe
    rwa [himgA, himgC] at h
  · have h := null_bridge hd ℓ _ _ hB' hR2 hBe
    rw [himgA, himgC, sub_sub_cancel] at h
    exact h

/-! ### Theorem 2 (upper bounds), raw form

`m(S) ≥ m` is written without any infimum: for every finite POVM and every assignment of a
state of `S` to each outcome, the total Born probability is at least `m`. The outer measure
is written as "some measurable superset of the ray-set has normalized measure at most …". -/

/-- `d = n + 2`; manuscript exponent `N = d - 1`; `v(m) = ((√(d-m) - √(N m))/d)^2`. -/
def Theorem2RawUpper : Prop :=
  ∀ n : ℕ, ∀ ℓ : Measure (V (n+2)), ℓ.IsAddHaarMeasure →
    (∀ m ∈ Ioc (0:ℝ) 1, ∀ S : Set (Fin (n+2) → Fin (n+2) → ℂ),
      S ⊆ {P | ∃ x : V (n+2), ‖x‖ = 1 ∧ proj x = P} → S.Nonempty →
      (∀ (k : ℕ) (E : Fin k → Matrix (Fin (n+2)) (Fin (n+2)) ℂ),
          (∀ i, (E i).PosSemidef) → ∑ i, E i = 1 →
          ∀ f : Fin k → (Fin (n+2) → Fin (n+2) → ℂ), (∀ i, f i ∈ S) →
          m ≤ ∑ i, (Matrix.trace (E i * Matrix.of (f i))).re) →
      ∃ T, MeasurableSet T ∧ S ⊆ T ∧
        (ℓ (Ioo (0:ℝ) 1 • {x : V (n+2) | ‖x‖ = 1 ∧ proj x ∈ T}) / ℓ (ball 0 1)).toReal ≤
          (((Real.sqrt (((n+2 : ℕ) : ℝ) - m) - Real.sqrt ((((n+2 : ℕ) : ℝ) - 1) * m))
            / ((n+2 : ℕ) : ℝ)) ^ 2) ^ (n+1)) ∧
    (∀ S : Set (Fin (n+2) → Fin (n+2) → ℂ),
      S ⊆ {P | ∃ x : V (n+2), ‖x‖ = 1 ∧ proj x = P} →
      (∀ F ⊆ S, F.Finite → F.Nonempty → ∃ ε > (0:ℝ),
        ∀ (k : ℕ) (E : Fin k → Matrix (Fin (n+2)) (Fin (n+2)) ℂ),
          (∀ i, (E i).PosSemidef) → ∑ i, E i = 1 →
          ∀ f : Fin k → (Fin (n+2) → Fin (n+2) → ℂ), (∀ i, f i ∈ F) →
          ε ≤ ∑ i, (Matrix.trace (E i * Matrix.of (f i))).re) →
      ∃ T, MeasurableSet T ∧ S ⊆ T ∧
        (ℓ (Ioo (0:ℝ) 1 • {x : V (n+2) | ‖x‖ = 1 ∧ proj x ∈ T}) / ℓ (ball 0 1)).toReal ≤
          (1 / ((n+2 : ℕ) : ℝ)) ^ (n+1))

/-- Infimum-free characterization (one direction): assignments bound the sum of infima. -/
theorem le_sum_sInf {X : Type*} {k : ℕ} (g : Fin k → X → ℝ) (S : Set X) (hS : S.Nonempty)
    (_hb : ∀ i x, 0 ≤ g i x) (m : ℝ)
    (h : ∀ f : Fin k → X, (∀ i, f i ∈ S) → m ≤ ∑ i, g i (f i)) :
    m ≤ ∑ i, sInf (g i '' S) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (k + 1) := by positivity
  have hex : ∀ i, ∃ x ∈ S, g i x < sInf (g i '' S) + ε / (k + 1) := by
    intro i
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hS.image _)
      (lt_add_of_pos_right (sInf (g i '' S)) hδ)
    exact ⟨x, hx, hlt⟩
  choose f hf hlt using hex
  calc m ≤ ∑ i, g i (f i) := h f hf
    _ ≤ ∑ i, (sInf (g i '' S) + ε / (k + 1)) := Finset.sum_le_sum fun i _ => (hlt i).le
    _ = ∑ i, sInf (g i '' S) + k * (ε / (k + 1)) := by
        rw [Finset.sum_add_distrib]; simp
    _ ≤ ∑ i, sInf (g i '' S) + ε := by
        gcongr
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

theorem mass_of_assign {d : ℕ} (S : Set (Ray d)) (hS : S.Nonempty) (m : ℝ)
    (h : ∀ (k : ℕ) (E : Fin k → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, (E i).PosSemidef) → ∑ i, E i = 1 →
      ∀ f : Fin k → Ray d, (∀ i, f i ∈ S) →
      m ≤ ∑ i, (Matrix.trace (E i * Matrix.of (f i).val)).re) :
    m ≤ commonMass S := by
  apply le_csInf (Cell.massValues_nonempty S hS)
  rintro a ⟨k, E, ⟨hpsd, hsum⟩, rfl⟩
  exact le_sum_sInf (fun i x => born x (E i)) S hS
    (fun i x => Cell.born_nonneg_of_posSemidef _ (hpsd i) x) m (h k E hpsd hsum)

theorem range_meas (d : ℕ) : MeasurableSet (range (@projector d)) := by
  have hc : IsCompact (range (@projector d)) := by
    have : range (@projector d) = Subtype.val '' range (@ray d) := by
      ext P; constructor
      · rintro ⟨x, rfl⟩; exact ⟨ray x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    rw [this]
    exact (isCompact_range ray_continuous).image continuous_subtype_val
  exact hc.isClosed.measurableSet

/-- Measurable hull, transported to raw matrix sets. -/
theorem hull_bridge {d : ℕ} (hd : 1 ≤ d) (ℓ : Measure (V d)) [ℓ.IsAddHaarMeasure]
    (S : Set (Fin d → Fin d → ℂ)) (hS : S ⊆ {P | ∃ x : V d, ‖x‖ = 1 ∧ proj x = P}) (c : ℝ)
    (h : (μ d).real (Subtype.val ⁻¹' S : Set (Ray d)) ≤ c) :
    ∃ T, MeasurableSet T ∧ S ⊆ T ∧
      (ℓ (Ioo (0:ℝ) 1 • {x : V d | ‖x‖ = 1 ∧ proj x ∈ T}) / ℓ (ball 0 1)).toReal ≤ c := by
  obtain ⟨T', hST', hT'm, hT'eq⟩ := exists_measurable_superset (μ d) (Subtype.val ⁻¹' S)
  refine ⟨Subtype.val '' T', (range_meas d).subtype_image hT'm, ?_, ?_⟩
  · intro P hP
    obtain ⟨x, hx, rfl⟩ := hS hP
    let u : UnitVec d := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
    exact ⟨ray u, hST' hP, rfl⟩
  · rw [mass_bridge hd ℓ _ ((range_meas d).subtype_image hT'm),
      preimage_image_eq _ Subtype.val_injective, measureReal_def, hT'eq]
    exact h

theorem nonempty_bridge {d : ℕ} (S : Set (Fin d → Fin d → ℂ))
    (hS : S ⊆ {P | ∃ x : V d, ‖x‖ = 1 ∧ proj x = P}) (hne : S.Nonempty) :
    (Subtype.val ⁻¹' S : Set (Ray d)).Nonempty := by
  obtain ⟨P, hP⟩ := hne
  obtain ⟨x, hx, rfl⟩ := hS hP
  exact ⟨ray ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩, hP⟩

theorem theorem2RawUpper : Theorem2RawUpper := by
  intro n ℓ hℓ
  have hd : 1 ≤ n + 2 := by omega
  refine ⟨fun m hm S hS hne hmass => ?_, fun S hS hfin => ?_⟩
  · have hm' : m ≤ commonMass (Subtype.val ⁻¹' S : Set (Ray (n+2))) :=
      mass_of_assign _ (nonempty_bridge S hS hne) m fun k E hpsd hsum f hf =>
        hmass k E hpsd hsum (fun i => (f i).val) hf
    have hb := ((Xyeorexa.fixed_mass n) m hm).1 _ (nonempty_bridge S hS hne) hm'
    obtain ⟨T, hT, hST, hle⟩ := hull_bridge hd ℓ S hS _ hb
    refine ⟨T, hT, hST, hle.trans (le_of_eq ?_)⟩
    simp only [radiusSq]
    congr 3 <;> push_cast <;> ring_nf
  · have hfp : finitePositive (Subtype.val ⁻¹' S : Set (Ray (n+2))) := by
      intro F hF hFfin hFne
      obtain ⟨ε, hε, hεb⟩ := hfin (Subtype.val '' F)
        (by rintro _ ⟨x, hx, rfl⟩; exact hF hx) (hFfin.image _) (hFne.image _)
      exact hε.trans_le (mass_of_assign F hFne ε fun k E hpsd hsum f hf =>
        hεb k E hpsd hsum (fun i => (f i).val) (fun i => ⟨f i, hf i, rfl⟩))
    have hb := (Xyeorexa.finite_endpoint n).1 _ hfp
    obtain ⟨T, hT, hST, hle⟩ := hull_bridge hd ℓ S hS _ hb
    refine ⟨T, hT, hST, hle.trans (le_of_eq ?_)⟩
    push_cast; ring_nf

/-! ### Theorem 2 (attainment), raw form -/

/-- Raw closed cap `{x x* : ‖x‖ = 1, 1 - v ≤ |⟨z,x⟩|²}` as a set of matrices. -/
def closedCapRaw {d : ℕ} (z : V d) (v : ℝ) : Set (Fin d → Fin d → ℂ) :=
  {P | ∃ x : V d, ‖x‖ = 1 ∧ 1 - v ≤ ‖inner ℂ z x‖ ^ 2 ∧ proj x = P}

/-- Raw open cap `{x x* : ‖x‖ = 1, 1 - v < |⟨z,x⟩|²}` as a set of matrices. -/
def openCapRaw {d : ℕ} (z : V d) (v : ℝ) : Set (Fin d → Fin d → ℂ) :=
  {P | ∃ x : V d, ‖x‖ = 1 ∧ 1 - v < ‖inner ℂ z x‖ ^ 2 ∧ proj x = P}

def vRaw (d : ℕ) (m : ℝ) : ℝ :=
  ((Real.sqrt ((d : ℝ) - m) - Real.sqrt (((d : ℝ) - 1) * m)) / (d : ℝ)) ^ 2

def Theorem2RawAttain : Prop :=
  ∀ n : ℕ, ∀ ℓ : Measure (V (n+2)), ℓ.IsAddHaarMeasure →
    (∀ m ∈ Ioc (0:ℝ) 1, ∀ z : V (n+2), ‖z‖ = 1 →
      MeasurableSet (closedCapRaw z (vRaw (n+2) m)) ∧
      (closedCapRaw z (vRaw (n+2) m)).Nonempty ∧
      (∀ (k : ℕ) (E : Fin k → Matrix (Fin (n+2)) (Fin (n+2)) ℂ),
          (∀ i, (E i).PosSemidef) → ∑ i, E i = 1 →
          ∀ f : Fin k → (Fin (n+2) → Fin (n+2) → ℂ), (∀ i, f i ∈ closedCapRaw z (vRaw (n+2) m)) →
          m ≤ ∑ i, (Matrix.trace (E i * Matrix.of (f i))).re) ∧
      (∀ m' > m, ∃ (k : ℕ) (E : Fin k → Matrix (Fin (n+2)) (Fin (n+2)) ℂ),
          (∀ i, (E i).PosSemidef) ∧ ∑ i, E i = 1 ∧
          ∃ f : Fin k → (Fin (n+2) → Fin (n+2) → ℂ), (∀ i, f i ∈ closedCapRaw z (vRaw (n+2) m)) ∧
          ∑ i, (Matrix.trace (E i * Matrix.of (f i))).re < m') ∧
      (ℓ (Ioo (0:ℝ) 1 • {x : V (n+2) | ‖x‖ = 1 ∧ proj x ∈ closedCapRaw z (vRaw (n+2) m)})
          / ℓ (ball 0 1)).toReal = vRaw (n+2) m ^ (n+1)) ∧
    (∀ z : V (n+2), ‖z‖ = 1 →
      MeasurableSet (openCapRaw z (1 / ((n+2 : ℕ) : ℝ))) ∧
      (∀ F ⊆ openCapRaw z (1 / ((n+2 : ℕ) : ℝ)), F.Finite → F.Nonempty → ∃ ε > (0:ℝ),
        ∀ (k : ℕ) (E : Fin k → Matrix (Fin (n+2)) (Fin (n+2)) ℂ),
          (∀ i, (E i).PosSemidef) → ∑ i, E i = 1 →
          ∀ f : Fin k → (Fin (n+2) → Fin (n+2) → ℂ), (∀ i, f i ∈ F) →
          ε ≤ ∑ i, (Matrix.trace (E i * Matrix.of (f i))).re) ∧
      (ℓ (Ioo (0:ℝ) 1 • {x : V (n+2) | ‖x‖ = 1 ∧ proj x ∈ openCapRaw z (1 / ((n+2 : ℕ) : ℝ))})
          / ℓ (ball 0 1)).toReal = (1 / ((n+2 : ℕ) : ℝ)) ^ (n+1))

/-- The other direction: every assignment dominates the common mass. -/
theorem commonMass_le_assign {d : ℕ} (S : Set (Ray d)) (hS : S.Nonempty)
    {k : ℕ} (E : Fin k → Matrix (Fin d) (Fin d) ℂ) (hpsd : ∀ i, (E i).PosSemidef)
    (hsum : ∑ i, E i = 1) (f : Fin k → Ray d) (hf : ∀ i, f i ∈ S) :
    commonMass S ≤ ∑ i, (Matrix.trace (E i * Matrix.of (f i).val)).re := by
  have hmem : (∑ i, sInf ((fun x => born x (E i)) '' S)) ∈ massValues S :=
    ⟨k, E, ⟨hpsd, hsum⟩, rfl⟩
  refine (csInf_le ⟨0, ?_⟩ hmem).trans (Finset.sum_le_sum fun i _ => ?_)
  · rintro a ⟨k', E', ⟨hp', _⟩, rfl⟩
    exact Finset.sum_nonneg fun i _ => le_csInf (hS.image _)
      (by rintro _ ⟨x, _, rfl⟩; exact Cell.born_nonneg_of_posSemidef _ (hp' i) x)
  · exact csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact Cell.born_nonneg_of_posSemidef _ (hpsd i) x⟩
      ⟨f i, hf i, rfl⟩

/-- Sharpness from the infimum. -/
theorem assign_lt {d : ℕ} (S : Set (Ray d)) (hS : S.Nonempty) {m' : ℝ}
    (hlt : commonMass S < m') :
    ∃ (k : ℕ) (E : Fin k → Matrix (Fin d) (Fin d) ℂ), (∀ i, (E i).PosSemidef) ∧ ∑ i, E i = 1 ∧
      ∃ f : Fin k → Ray d, (∀ i, f i ∈ S) ∧
        ∑ i, (Matrix.trace (E i * Matrix.of (f i).val)).re < m' := by
  obtain ⟨_, ⟨k, E, ⟨hpsd, hsum⟩, rfl⟩, ha⟩ :=
    exists_lt_of_csInf_lt (Cell.massValues_nonempty S hS) hlt
  set a := ∑ i, sInf ((fun x => born x (E i)) '' S)
  have hδ : 0 < (m' - a) / (k + 1) := div_pos (by linarith) (by positivity)
  have hex : ∀ i, ∃ x ∈ S, born x (E i) < sInf ((fun x => born x (E i)) '' S) + (m' - a) / (k + 1) := by
    intro i
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hS.image _)
      (lt_add_of_pos_right (sInf ((fun x => born x (E i)) '' S)) hδ)
    exact ⟨x, hx, hlt⟩
  choose f hf hlt' using hex
  refine ⟨k, E, hpsd, hsum, f, hf, ?_⟩
  calc ∑ i, (Matrix.trace (E i * Matrix.of (f i).val)).re = ∑ i, born (f i) (E i) := rfl
    _ ≤ ∑ i, (sInf ((fun x => born x (E i)) '' S) + (m' - a) / (k + 1)) :=
        Finset.sum_le_sum fun i _ => (hlt' i).le
    _ = a + k * ((m' - a) / (k + 1)) := by rw [Finset.sum_add_distrib]; simp [a]
    _ < m' := by
        have : (k:ℝ) * ((m' - a) / (k + 1)) < m' - a := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
        linarith

theorem closedCap_image {d : ℕ} (z : UnitVec d) (v : ℝ) :
    (Subtype.val '' closedRayCap z v : Set (Fin d → Fin d → ℂ)) = closedCapRaw z.val v := by
  ext P
  simp only [closedRayCap, closedCapRaw, mem_image, mem_setOf_eq]
  constructor
  · rintro ⟨q, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x.val, mem_sphere_zero_iff_norm.mp x.2, hx, rfl⟩
  · rintro ⟨x, hx, hp, rfl⟩
    exact ⟨ray ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩, ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx⟩, hp, rfl⟩, rfl⟩

theorem openCap_image {d : ℕ} (z : UnitVec d) (v : ℝ) :
    (Subtype.val '' rayCap z v : Set (Fin d → Fin d → ℂ)) = openCapRaw z.val v := by
  ext P
  simp only [rayCap, openCapRaw, mem_image, mem_setOf_eq]
  constructor
  · rintro ⟨q, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x.val, mem_sphere_zero_iff_norm.mp x.2, hx, rfl⟩
  · rintro ⟨x, hx, hp, rfl⟩
    exact ⟨ray ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩, ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx⟩, hp, rfl⟩, rfl⟩

theorem theorem2RawAttain : Theorem2RawAttain := by
  intro n ℓ hℓ
  have hd : 1 ≤ n + 2 := by omega
  have hv : ∀ m, vRaw (n+2) m = radiusSq (n+1) m := by
    intro m; simp only [vRaw, radiusSq]; congr 3 <;> push_cast <;> ring_nf
  refine ⟨fun m hm z hz => ?_, fun z hz => ?_⟩
  · set z' : UnitVec (n+2) := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    obtain ⟨hne, hmass, hvol⟩ := ((Xyeorexa.fixed_mass n) m hm).2 z'
    have hC : closedCapRaw z (vRaw (n+2) m) = Subtype.val '' closedRayCap z' (radiusSq (n+1) m) := by
      rw [closedCap_image, hv]
    have hK : IsCompact (closedRayCap z' (radiusSq (n+1) m)) :=
      ((isClosed_le continuous_const ((continuous_norm.comp ((continuous_const.inner
        continuous_subtype_val))).pow 2)).isCompact).image ray_continuous
    have hCm : MeasurableSet (closedCapRaw z (vRaw (n+2) m)) := by
      rw [hC]; exact (range_meas _).subtype_image hK.isClosed.measurableSet
    refine ⟨hCm, ?_, fun k E hpsd hsum f hf => ?_, fun m' hm' => ?_, ?_⟩
    · rw [hC]; exact hne.image _
    · rw [hC] at hf
      choose g hg hgf using hf
      have := commonMass_le_assign _ hne E hpsd hsum g hg
      rw [hmass] at this
      simpa only [← hgf] using this
    · obtain ⟨k, E, hpsd, hsum, f, hf, hlt⟩ := assign_lt _ hne (hmass.symm ▸ hm')
      refine ⟨k, E, hpsd, hsum, fun i => (f i).val, fun i => ?_, hlt⟩
      rw [hC]; exact ⟨f i, hf i, rfl⟩
    · rw [mass_bridge hd ℓ _ hCm, hC, preimage_image_eq _ Subtype.val_injective, hvol, hv]
  · set z' : UnitVec (n+2) := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    obtain ⟨hfp, hvol⟩ := (Xyeorexa.finite_endpoint n).2 z'
    have hr : (1 / ((n+2 : ℕ) : ℝ)) = 1 / ((n:ℝ) + 2) := by push_cast; ring
    have hC : openCapRaw z (1 / ((n+2 : ℕ) : ℝ)) = Subtype.val '' rayCap z' (1 / ((n:ℝ) + 2)) := by
      rw [openCap_image, hr]
    have hopen : IsOpen (rayCap z' (1 / ((n:ℝ) + 2))) :=
      (sharp_pair n z' _ ⟨by positivity, by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]⟩).1
    have hCm : MeasurableSet (openCapRaw z (1 / ((n+2 : ℕ) : ℝ))) := by
      rw [hC]; exact (range_meas _).subtype_image hopen.measurableSet
    refine ⟨hCm, fun F hF hFfin hFne => ?_, ?_⟩
    · rw [hC] at hF
      set F' : Set (Ray (n+2)) := Subtype.val ⁻¹' F
      have hF'ne : F'.Nonempty := by
        obtain ⟨P, hP⟩ := hFne
        obtain ⟨q, -, rfl⟩ := hF hP
        exact ⟨q, hP⟩
      have hF'sub : F' ⊆ rayCap z' (1 / ((n:ℝ) + 2)) := by
        intro q hq
        obtain ⟨q', hq', he⟩ := hF hq
        rwa [Subtype.val_injective he] at hq'
      have hpos := hfp F' hF'sub (hFfin.preimage Subtype.val_injective.injOn) hF'ne
      refine ⟨commonMass F', hpos, fun k E hpsd hsum f hf => ?_⟩
      have hf' : ∀ i, ∃ q : Ray (n+2), q ∈ F' ∧ q.val = f i := by
        intro i
        obtain ⟨q, -, hq⟩ := hF (hf i)
        exact ⟨q, by change q.val ∈ F; rw [hq]; exact hf i, hq⟩
      choose g hg hgf using hf'
      have := commonMass_le_assign F' hF'ne E hpsd hsum g hg
      simpa only [← hgf] using this
    · rw [mass_bridge hd ℓ _ hCm, hC, preimage_image_eq _ Subtype.val_injective, hvol, hr]

/-! ### Sharp pairs, raw form -/

theorem incidence_eq (n : ℕ) (η : Measure (Matrix.unitaryGroup (Fin (n+2)) ℂ))
    [IsProbabilityMeasure η] [η.IsMulLeftInvariant]
    (A B : Set (Fin (n+2) → Fin (n+2) → ℂ)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    η {U | proj (col 0 U) ∈ A ∧ proj (col 1 U) ∈ B} =
      ν n ((Subtype.val ⁻¹' A : Set (Ray (n+2))) ×ˢ (Subtype.val ⁻¹' B : Set (Ray (n+2)))) := by
  have hA' : MeasurableSet (Subtype.val ⁻¹' A : Set (Ray (n+2))) := measurable_subtype_coe hA
  have hB' : MeasurableSet (Subtype.val ⁻¹' B : Set (Ray (n+2))) := measurable_subtype_coe hB
  rw [← haar_event hA'.nullMeasurableSet hB'.nullMeasurableSet, ← map_Φ η]
  have he : (⟨1, by omega⟩ : Fin (n+2)) = 1 := by ext; simp
  have hmeasE : MeasurableSet {U : Frame (n+2) |
      ray (act U (basisPoint ⟨0, by omega⟩)) ∈ (Subtype.val ⁻¹' A : Set (Ray (n+2))) ∧
      ray (act U (basisPoint ⟨1, by omega⟩)) ∈ (Subtype.val ⁻¹' B : Set (Ray (n+2)))} :=
    ((column_continuous _).measurable hA').inter ((column_continuous _).measurable hB')
  rw [Measure.map_apply Φ_continuous.measurable hmeasE]
  congr 1
  ext U
  simp only [mem_preimage, mem_setOf_eq, he]
  rw [← Φ_col U 0, ← Φ_col U 1]
  rfl

/-- Complementary open caps about one axis attain equality in Theorem 3. -/
def SharpPairRaw : Prop :=
  ∀ n : ℕ, ∀ ℓ : Measure (V (n+2)), ℓ.IsAddHaarMeasure →
  ∀ η : Measure (Matrix.unitaryGroup (Fin (n+2)) ℂ), IsProbabilityMeasure η →
    η.IsMulLeftInvariant →
  ∀ z : V (n+2), ‖z‖ = 1 → ∀ r ∈ Icc (0:ℝ) 1,
    η {U | proj (col 0 U) ∈ openCapRaw z r ∧ proj (col 1 U) ∈ openCapRaw z (1 - r)} = 0 ∧
    (ℓ (Ioo (0:ℝ) 1 • {x : V (n+2) | ‖x‖ = 1 ∧ proj x ∈ openCapRaw z r})
      / ℓ (ball 0 1)).toReal = r ^ (n+1) ∧
    (ℓ (Ioo (0:ℝ) 1 • {x : V (n+2) | ‖x‖ = 1 ∧ proj x ∈ openCapRaw z (1 - r)})
      / ℓ (ball 0 1)).toReal = (1 - r) ^ (n+1)

theorem sharpPairRaw : SharpPairRaw := by
  intro n ℓ hℓ η hη hinv z hz r hr
  have hd : 1 ≤ n + 2 := by omega
  set z' : UnitVec (n+2) := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨ho1, ho2, hzero, hv1, hv2⟩ := sharp_pair n z' r hr
  have hm1 : MeasurableSet (openCapRaw z r) := by
    rw [← openCap_image z' r]; exact (range_meas _).subtype_image ho1.measurableSet
  have hm2 : MeasurableSet (openCapRaw z (1 - r)) := by
    rw [← openCap_image z' (1 - r)]; exact (range_meas _).subtype_image ho2.measurableSet
  have hp1 : (Subtype.val ⁻¹' openCapRaw z r : Set (Ray (n+2))) = rayCap z' r := by
    rw [← openCap_image z' r, preimage_image_eq _ Subtype.val_injective]
  have hp2 : (Subtype.val ⁻¹' openCapRaw z (1 - r) : Set (Ray (n+2))) = rayCap z' (1 - r) := by
    rw [← openCap_image z' (1 - r), preimage_image_eq _ Subtype.val_injective]
  refine ⟨?_, ?_, ?_⟩
  · rw [incidence_eq n η _ _ hm1 hm2, hp1, hp2, hzero]
  · rw [mass_bridge hd ℓ _ hm1, hp1, hv1]
  · rw [mass_bridge hd ℓ _ hm2, hp2, hv2]

/-! ## Results -/

#print axioms montinaRaw
#print axioms twoSetRaw
#print axioms rigidityRaw
#print axioms theorem2RawUpper
#print axioms theorem2RawAttain
#print axioms sharpPairRaw

end Audit
