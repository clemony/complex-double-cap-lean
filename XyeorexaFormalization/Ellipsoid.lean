import XyeorexaFormalization.CapLaw
import XyeorexaFormalization.Diagonal

/-! Theorem 2, pp. 4–5. The exact Haar volume of a diagonal ellipsoid.
The coordinates pᵢ are the individual product factors, in (0,1].
-/
noncomputable section
open Set MeasureTheory Metric
open scoped Pointwise ENNReal
namespace Xyeorexa.Ellipsoid
open CapLaw (transverseSq productBall volume_productBall_section)
variable {k : ℕ}

def energy (p : Fin k → ℝ) (y : Fin k → ℂ) : ℝ := ∑ j, ‖y j‖^2 / p j

def cone (p : Fin k → ℝ) : Set (ℂ × (Fin k → ℂ)) :=
  {w | energy p w.2 ≤ ‖w.1‖^2 + transverseSq w.2 ∧ ‖w.1‖^2 + transverseSq w.2 < 1}

def sectionSet (p : Fin k → ℝ) : Set (UnitVec (k+1)) :=
  {x | energy p (fun j => x.val j.succ) ≤ 1}

theorem energy_stretch (p : Fin k → ℝ) (hp : ∀ j, 0 < p j) (y : Fin k → ℂ) :
    transverseSq (stretch p y) = energy p y := by
  unfold transverseSq energy
  apply Finset.sum_congr rfl
  intro j _
  rw [stretch, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt (hp j).le]
  ring

theorem energy_lower (p : Fin k → ℝ) (hp : ∀ j, p j ∈ Ioc (0:ℝ) 1) (y : Fin k → ℂ) :
    transverseSq y ≤ energy p y := by
  apply Finset.sum_le_sum
  intro j _
  exact le_div_self (sq_nonneg _) (hp j).1 (hp j).2

theorem volume_cone (p : Fin k → ℝ) (hp : ∀ j, p j ∈ Ioc (0:ℝ) 1) :
    volume (cone p) = ENNReal.ofReal (∏ i, p i) * volume (productBall k) := by
  let f := fun y : Fin k → ℂ => ENNReal.ofReal (1 - transverseSq y) * (NNReal.pi : ℝ≥0∞)
  have hf : Measurable f := by unfold f transverseSq; fun_prop
  have hC : MeasurableSet (cone p) := by
    unfold cone energy transverseSq
    measurability
  have hB : MeasurableSet (productBall k) := by
    unfold productBall transverseSq
    measurability
  have hpos (i : Fin k) := (hp i).1
  have hvol : volume (productBall k) = ∫⁻ y, f y := by
    rw [Measure.volume_eq_prod ℂ (Fin k → ℂ), Measure.prod_apply_symm hB]
    exact lintegral_congr (volume_productBall_section k)
  have hsec (y : Fin k → ℂ) :
      volume ((fun z : ℂ => (z, y)) ⁻¹' cone p) = f (stretch p y) := by
    unfold f
    rw [energy_stretch p hpos]
    simp only [cone, Set.preimage_ofPred_eq]
    exact annulus (q := transverseSq y) (e := energy p y) (energy_lower p hp y)
  rw [hvol, Measure.volume_eq_prod ℂ (Fin k → ℂ), Measure.prod_apply_symm hC]
  calc
    _ = ∫⁻ y, f (stretch p y) ∂(volume : Measure (Fin k → ℂ)) := lintegral_congr hsec
    _ = ∫⁻ y, f y ∂Measure.map (stretch p) volume :=
      (lintegral_map hf (stretch_cont p).measurable).symm
    _ = _ := by rw [stretch_map p hpos, lintegral_smul_measure, smul_eq_mul]

theorem energy_smul (p : Fin k → ℝ) (y : Fin k → ℂ) (t : ℝ) :
    energy p (t • y) = t^2 * energy p y := by
  simp only [energy, Finset.mul_sum, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem preimage_cone (p : Fin k → ℝ) (x : Vec (k+1)) :
    splitCoord k x ∈ cone p ↔ energy p (fun j => x j.succ) ≤ ‖x‖^2 ∧ ‖x‖ < 1 := by
  have hs : ‖x 0‖ ^ 2 + transverseSq (fun j : Fin k => x j.succ) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    rfl
  simp only [splitCoord_apply, cone, mem_ofPred_eq, hs]
  simp

theorem radial_section (p : Fin k → ℝ) :
    Ioo (0:ℝ) 1 • (Subtype.val '' sectionSet p) =
      (splitCoord k ⁻¹' cone p) \ {0} := by
  ext x
  rw [mem_sdiff, mem_preimage, preimage_cone, mem_singleton_iff]
  constructor
  · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
    have hn : ‖t • y.val‖ = t := by simp [norm_smul, abs_of_pos ht.1]
    have hq : (fun j : Fin k => (t • y.val) j.succ) =
        t • (fun j : Fin k => y.val j.succ) := rfl
    rw [hn, hq, energy_smul]
    exact ⟨⟨mul_le_of_le_one_right (sq_nonneg _) hy, ht.2⟩,
      norm_ne_zero_iff.mp (hn.symm ▸ ht.1.ne')⟩
  · rintro ⟨⟨he,hx⟩,hn⟩
    have ht := norm_pos_iff.mpr hn
    let y : UnitVec (k+1) := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_cancel₀ ht.ne'])⟩
    have hy : y ∈ sectionSet p := by
      change energy p (‖x‖⁻¹ • (fun j : Fin k => x j.succ)) ≤ 1
      rw [energy_smul, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos ht), mul_one]
      exact he
    refine Set.mem_smul.mpr ⟨‖x‖, ⟨ht,hx⟩, y.val, ⟨y,hy,rfl⟩, ?_⟩
    change ‖x‖ • ‖x‖⁻¹ • x = x
    exact smul_inv_smul₀ ht.ne' x

theorem section_volume (p : Fin k → ℝ) (hp : ∀ j, p j ∈ Ioc (0:ℝ) 1) :
    (σ (k+1)).real (sectionSet p) = ∏ i, p i := by
  let S := (volume : Measure (Vec (k+1))).toSphere
  have h₀ : S univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume)
  have hB : splitCoord k ⁻¹' productBall k = ball (0 : Vec (k+1)) 1 := by
    ext x
    have hs : ‖x 0‖ ^ 2 + transverseSq (fun j : Fin k => x j.succ) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      rfl
    simp [splitCoord_apply, productBall, hs]
  have hm : MeasurableSet (sectionSet p) := by
    apply measurableSet_le _ measurable_const
    unfold energy
    fun_prop
  have hv : S (sectionSet p) = S univ * ENNReal.ofReal (∏ i, p i) := by
    unfold S
    rw [Measure.toSphere_apply' _ hm, radial_section, measure_sdiff_null (measure_singleton _),
      splitCoord_ratio _ _ (volume_cone p hp), hB, Measure.toSphere_apply_univ]
    ac_rfl
  change ((S univ)⁻¹ • S : Measure (UnitVec (k+1))).real (sectionSet p) = _
  rw [measureReal_def, smul_apply, smul_eq_mul, hv,
    ENNReal.inv_mul_cancel_left h₀ (measure_ne_top _ _),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => (hp i).1.le)]

end Xyeorexa.Ellipsoid
