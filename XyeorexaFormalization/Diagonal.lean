import XyeorexaFormalization.Coordinates
/-!
# Diagonal scaling and planar sections for the independent Theorem 2 calculation
Each ℂ coordinate contributes a factor of its squared dilation.
-/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace Xyeorexa.Ellipsoid
variable {k : ℕ}

def stretch (p : Fin k → ℝ) (y : Fin k → ℂ) (j : Fin k) : ℂ :=
  (Real.sqrt (p j))⁻¹ • y j

theorem stretch_cont (p : Fin k → ℝ) : Continuous (stretch p) := by
  unfold stretch
  fun_prop

theorem complex_stretch {p : ℝ} (hp : 0 < p) :
    Measure.map (fun x : ℂ => (Real.sqrt p)⁻¹ • x) volume =
      ENNReal.ofReal p • (volume : Measure ℂ) := by
  have h := Real.sqrt_pos.mpr hp
  rw [Measure.map_addHaar_smul _ (inv_ne_zero h.ne'), Complex.finrank_real_complex,
    inv_pow, inv_inv, Real.sq_sqrt hp.le, abs_of_pos hp]

theorem stretch_map (p : Fin k → ℝ) (hp : ∀ i, 0 < p i) :
    Measure.map (stretch p) volume =
      ENNReal.ofReal (∏ i, p i) • (volume : Measure (Fin k → ℂ)) := by
  let c := ENNReal.ofReal (∏ i, p i)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ => hp i)).ne'
  have ht : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have aux : (volume : Measure (Fin k → ℂ)) = c⁻¹ • Measure.map (stretch p) volume := by
    apply Measure.pi_eq (μ := fun _ : Fin k => (volume : Measure ℂ))
    intro s hs
    have he : stretch p ⁻¹' univ.pi s =
        univ.pi (fun i => (fun x : ℂ => (Real.sqrt (p i))⁻¹ • x) ⁻¹' s i) := by
      ext y
      simp [stretch]
    rw [smul_apply, smul_eq_mul, Measure.map_apply (stretch_cont p).measurable
      (.univ_pi hs), he]
    change c⁻¹ * Measure.pi (fun _ : Fin k => (volume : Measure ℂ)) _ = _
    rw [Measure.pi_pi]
    have hsec (i : Fin k) :
        volume ((fun x : ℂ => (Real.sqrt (p i))⁻¹ • x) ⁻¹' s i) =
          ENNReal.ofReal (p i) * volume (s i) := by
      rw [← Measure.map_apply (by fun_prop) (hs i), complex_stretch (hp i), smul_apply, smul_eq_mul]
    simp_rw [hsec]
    rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hp i).le),
      ENNReal.inv_mul_cancel_left hc ht]
  change _ = c • _
  conv_rhs => rw [aux, smul_smul, ENNReal.mul_inv_cancel hc ht, one_smul]

theorem disk (t : ℝ) :
    volume {z : ℂ | ‖z‖ ^ 2 < t} = ENNReal.ofReal t * (NNReal.pi : ℝ≥0∞) := by
  have he : {z : ℂ | ‖z‖ ^ 2 < t} = ball (0 : ℂ) (Real.sqrt t) := by
    ext z
    rw [mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg z)]
    rfl
  rw [he, Complex.volume_ball]
  by_cases ht : 0 ≤ t
  · rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt ht]
  · rw [Real.sqrt_eq_zero_of_nonpos (not_le.mp ht).le,
      ENNReal.ofReal_eq_zero.mpr (not_le.mp ht).le]
    simp

theorem annulus {q e : ℝ} (hq : q ≤ e) :
    volume {z : ℂ | e ≤ ‖z‖ ^ 2 + q ∧ ‖z‖ ^ 2 + q < 1} =
      ENNReal.ofReal (1-e) * (NNReal.pi : ℝ≥0∞) := by
  by_cases he : e < 1
  · have hs : {z : ℂ | e ≤ ‖z‖ ^ 2 + q ∧ ‖z‖ ^ 2 + q < 1} =
        {z : ℂ | ‖z‖ ^ 2 < 1-q} \ {z : ℂ | ‖z‖ ^ 2 < e-q} := by
      ext z
      simp only [mem_ofPred_eq, mem_sdiff, not_lt]
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    have hsub : {z : ℂ | ‖z‖ ^ 2 < e-q} ⊆ {z : ℂ | ‖z‖ ^ 2 < 1-q} :=
      fun _ h => lt_trans h (show e-q < 1-q by linarith)
    have hmeas : MeasurableSet {z : ℂ | ‖z‖ ^ 2 < e-q} :=
      measurableSet_lt (by fun_prop) measurable_const
    rw [hs, measure_sdiff hsub hmeas.nullMeasurableSet (by rw [disk]; finiteness), disk, disk,
      ← ENNReal.sub_mul (by intros; finiteness), ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hq)]
    congr 2
    ring
  · have hs : {z : ℂ | e ≤ ‖z‖ ^ 2 + q ∧ ‖z‖ ^ 2 + q < 1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => he (h.1.trans_lt h.2)
    rw [hs, measure_empty, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt he)), zero_mul]

end Xyeorexa.Ellipsoid
