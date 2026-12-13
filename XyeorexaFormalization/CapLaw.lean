import Mathlib

open Set MeasureTheory Metric
open scoped ENNReal Pointwise

namespace Xyeorexa.CapLaw

noncomputable section

/-- The unit sphere in the complex Euclidean space of complex dimension `n+1`. -/
abbrev Ambient (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

/-- The complex-coordinate cap in the unit sphere. -/
def cap (n : ℕ) (r : ℝ) : Set (Metric.sphere (0 : Ambient n) 1) :=
  {x | 1 - r < ‖(x.1) 0‖ ^ 2}

/-- The radial cone in the unit ball corresponding to a complex-coordinate cap. -/
def radialCap (n : ℕ) (r : ℝ) : Set (Ambient n) :=
  {z | ‖z 0‖ ^ 2 > (1 - r) * ‖z‖ ^ 2 ∧ ‖z‖ < 1}

/-- Radial projection turns the cap into its homogeneous cone inside the unit ball. -/
theorem radial_image_cap (n : ℕ) (r : ℝ) :
    (Ioo (0 : ℝ) 1) • ((↑) '' cap n r) = radialCap n r \ {0} := by
  ext z
  constructor
  · intro hz
    rcases Set.mem_smul.mp hz with ⟨t, ht, w, hw, hEq⟩
    subst z
    simp only [Set.mem_image] at hw
    rcases hw with ⟨x, hx, hEqx⟩
    subst w
    change 1 - r < ‖(x : Ambient n) 0‖ ^ 2 at hx
    have ht0 : 0 < t := ht.1
    have htn : 0 ≤ t := ht0.le
    have hnorm : ‖(x : Ambient n)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using x.property
    have hcoord : ‖(t • (x : Ambient n)) 0‖ ^ 2 = t ^ 2 * ‖(x : Ambient n) 0‖ ^ 2 := by
      rw [WithLp.ofLp_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg htn]
      ring
    have hnormz : ‖t • (x : Ambient n)‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htn, hnorm, mul_one]
    refine ⟨?_, ?_⟩
    · change ‖(t • (x : Ambient n)) 0‖ ^ 2 > (1 - r) * ‖t • (x : Ambient n)‖ ^ 2 ∧ _
      constructor
      · rw [hcoord, hnormz]
        nlinarith [mul_lt_mul_of_pos_right hx (sq_pos_of_pos ht0)]
      · rw [hnormz]
        exact ht.2
    · simp only [Set.mem_singleton_iff]
      intro hz
      have hnz : ‖t • (x : Ambient n)‖ = 0 := by rw [hz]; simp
      rw [hnormz] at hnz
      linarith [ht0]
  · intro hz
    simp only [Set.mem_sdiff, mem_singleton_iff, radialCap, mem_ofPred_eq] at hz
    obtain ⟨⟨hzcone, hznorm⟩, hzne⟩ := hz
    let t : ℝ := ‖z‖
    have ht0 : 0 < t := by
      dsimp [t]
      exact norm_pos_iff.mpr hzne
    have ht1 : t < 1 := hznorm
    let x : Ambient n := t⁻¹ • z
    have hnormx : ‖x‖ = 1 := by
      dsimp [x]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht0]
      change t⁻¹ * ‖z‖ = 1
      simpa [t] using (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzne))
    have hcoord : ‖x 0‖ ^ 2 = (t⁻¹) ^ 2 * ‖z 0‖ ^ 2 := by
      change ‖((t⁻¹) • z.ofLp) 0‖ ^ 2 = (t⁻¹) ^ 2 * ‖z.ofLp 0‖ ^ 2
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
      ring
    have hcap : 1 - r < ‖x 0‖ ^ 2 := by
      rw [hcoord]
      have htn : t ^ 2 > 0 := sq_pos_of_pos ht0
      have hzcone' : (1 - r) * t ^ 2 < ‖z 0‖ ^ 2 := by simpa [t] using hzcone
      have hmul := mul_lt_mul_of_pos_right hzcone' (sq_pos_of_pos (inv_pos.mpr ht0))
      calc
        1 - r = (1 - r) * (t ^ 2 * (t⁻¹) ^ 2) := by field_simp [ne_of_gt ht0]
        _ < ‖z 0‖ ^ 2 * (t⁻¹) ^ 2 := by simpa [mul_assoc, mul_comm] using hmul
        _ = (t⁻¹) ^ 2 * ‖z 0‖ ^ 2 := by ring
    have hx : x ∈ Metric.sphere (0 : Ambient n) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, hnormx]
    have hxcap : (⟨x, hx⟩ : Metric.sphere (0 : Ambient n) 1) ∈ cap n r := hcap
    refine Set.mem_smul.mpr ⟨t, ⟨ht0, ht1⟩, x, ?_, ?_⟩
    · exact Set.mem_image_of_mem Subtype.val hxcap
    · dsimp [x]
      rw [smul_smul]
      simp [t, ht0.ne' ]

/-- Haar-to-sphere reduces cap measure to the volume of its radial cone. -/
theorem cap_measure_eq_cone (n : ℕ) (r : ℝ) :
    (volume : Measure (Ambient n)).toSphere (cap n r) =
      (Module.finrank ℝ (Ambient n) : ℝ≥0∞) * volume (radialCap n r \ {0}) := by
  rw [Measure.toSphere_apply' (μ := (volume : Measure (Ambient n))) ?_]
  · rw [radial_image_cap]
  · have hcont : Continuous (fun x : Metric.sphere (0 : Ambient n) 1 => ‖(x : Ambient n) 0‖ ^ 2) := by
      fun_prop
    exact measurableSet_lt measurable_const hcont.measurable

/-- Squared Euclidean norm on the transverse complex coordinates. -/
def transverseSq {n : ℕ} (y : Fin n → ℂ) : ℝ := ∑ i, ‖y i‖ ^ 2

/-- The unit ball in the split coordinates `ℂ × ℂ^n`. -/
def productBall (n : ℕ) : Set (ℂ × (Fin n → ℂ)) :=
  {p | ‖p.1‖ ^ 2 + transverseSq p.2 < 1}

/-- The homogeneous cone inside the unit ball in split coordinates. -/
def productRadialCap (n : ℕ) (r : ℝ) : Set (ℂ × (Fin n → ℂ)) :=
  {p | ‖p.1‖ ^ 2 > (1 - r) * (‖p.1‖ ^ 2 + transverseSq p.2) ∧
    ‖p.1‖ ^ 2 + transverseSq p.2 < 1}

private lemma transverseSq_nonneg {n : ℕ} (y : Fin n → ℂ) : 0 ≤ transverseSq y := by
  apply Finset.sum_nonneg
  intro i hi
  positivity

lemma volume_productBall_section (n : ℕ) (y : Fin n → ℂ) :
    volume {z : ℂ | ‖z‖ ^ 2 + transverseSq y < 1} =
      ENNReal.ofReal (1 - transverseSq y) * (NNReal.pi : ℝ≥0∞) := by
  let q := transverseSq y
  have hq : 0 ≤ q := transverseSq_nonneg y
  by_cases h : q < 1
  · have hs : {z : ℂ | ‖z‖ ^ 2 + q < 1} = Metric.ball (0 : ℂ) (Real.sqrt (1 - q)) := by
      ext z
      rw [Metric.mem_ball, dist_zero_right]
      rw [Real.lt_sqrt (norm_nonneg z)]
      constructor
      · intro hz
        change ‖z‖ ^ 2 + q < 1 at hz
        nlinarith
      · intro hz
        change ‖z‖ ^ 2 < 1 - q at hz
        change ‖z‖ ^ 2 + q < 1
        linarith
    rw [hs, Complex.volume_ball]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt (by linarith : 0 ≤ 1 - q)]
  · have hs : {z : ℂ | ‖z‖ ^ 2 + q < 1} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      have : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
      linarith
    rw [hs, measure_empty]
    have hq' : 1 - q ≤ 0 := by linarith
    rw [ENNReal.ofReal_eq_zero.mpr hq']
    simp

private lemma volume_productCap_section {n : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (y : Fin n → ℂ) :
    volume {z : ℂ | ‖z‖ ^ 2 > (1 - r) * (‖z‖ ^ 2 + transverseSq y) ∧
      ‖z‖ ^ 2 + transverseSq y < 1} =
      ENNReal.ofReal (1 - transverseSq y / r) * (NNReal.pi : ℝ≥0∞) := by
  let q := transverseSq y
  have hq : 0 ≤ q := transverseSq_nonneg y
  by_cases hqr : q < r
  · let a := ((1 - r) / r) * q
    let b := 1 - q
    have ha : 0 ≤ a := by
      dsimp [a]
      exact mul_nonneg (div_nonneg (by linarith) hr.le) hq
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hab : a < b := by
      dsimp [a, b]
      have : q / r < 1 := (div_lt_one hr).2 hqr
      field_simp
      nlinarith [hr, hr1]
    have hs : {z : ℂ | ‖z‖ ^ 2 > (1 - r) * (‖z‖ ^ 2 + q) ∧
        ‖z‖ ^ 2 + q < 1} =
        Metric.ball (0 : ℂ) (Real.sqrt b) \ Metric.closedBall 0 (Real.sqrt a) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
        Metric.mem_closedBall]
      change (‖z‖ ^ 2 > (1 - r) * (‖z‖ ^ 2 + q) ∧ ‖z‖ ^ 2 + q < 1) ↔
        (‖z‖ < Real.sqrt b ∧ ¬ ‖z‖ ≤ Real.sqrt a)
      constructor
      · rintro ⟨hcone, hball⟩
        constructor
        · apply (Real.lt_sqrt (norm_nonneg z)).2
          dsimp [b]
          linarith
        · intro hclosed
          have hrad : a < ‖z‖ ^ 2 := by
            dsimp [a]
            have hcone' : (1 - r) * q < r * ‖z‖ ^ 2 := by nlinarith [hcone]
            rw [div_mul_eq_mul_div]
            exact (div_lt_iff₀ hr).2 (by simpa [mul_comm] using hcone')
          have hsqrt : Real.sqrt a < ‖z‖ := (Real.sqrt_lt ha (norm_nonneg z)).2 hrad
          exact (not_le_of_gt hsqrt) hclosed
      · rintro ⟨hball, hclosed⟩
        have hradTop : ‖z‖ ^ 2 < b := (Real.lt_sqrt (norm_nonneg z)).1 hball
        have hradBot : a < ‖z‖ ^ 2 := by
          have hnot : ¬ ‖z‖ ≤ Real.sqrt a := hclosed
          have hsqrt : Real.sqrt a < ‖z‖ := lt_of_not_ge hnot
          exact (Real.sqrt_lt ha (norm_nonneg z)).1 hsqrt
        constructor
        · dsimp [a, b] at hradTop hradBot ⊢
          have hradBot' : ((1 - r) * q) / r < ‖z‖ ^ 2 := by
            calc
              ((1 - r) * q) / r = ((1 - r) / r) * q := by field_simp [ne_of_gt hr]
              _ = a := by rfl
              _ < ‖z‖ ^ 2 := hradBot
          have hcone' : (1 - r) * q < r * ‖z‖ ^ 2 := by
            simpa [mul_comm] using (div_lt_iff₀ hr).1 hradBot'
          nlinarith [hcone']
        · dsimp [b] at hradTop
          linarith
    have hsubset : Metric.closedBall (0 : ℂ) (Real.sqrt a) ⊆
        Metric.ball 0 (Real.sqrt b) := Metric.closedBall_subset_ball (Real.sqrt_lt_sqrt ha hab)
    rw [hs, measure_sdiff hsubset (measurableSet_closedBall.nullMeasurableSet)
      (by rw [Complex.volume_closedBall]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)]
    have hball : volume (Metric.ball (0 : ℂ) (Real.sqrt b)) = ENNReal.ofReal b * (NNReal.pi : ℝ≥0∞) := by
      rw [Complex.volume_ball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg b) 2, Real.sq_sqrt hb]
    have hclosed : volume (Metric.closedBall (0 : ℂ) (Real.sqrt a)) = ENNReal.ofReal a * (NNReal.pi : ℝ≥0∞) := by
      rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg a) 2, Real.sq_sqrt ha]
    rw [hball, hclosed]
    have hba : b - a = 1 - q / r := by dsimp [a, b]; field_simp; ring
    by_cases ha0 : a = 0
    · have hbEq : b = 1 - q / r := by simpa [ha0] using hba
      simp [ha0, hbEq, q]
    · have hapos : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.mpr (lt_of_le_of_ne ha (Ne.symm ha0))
      have hbpos : 0 < b := by dsimp [b]; linarith [hr1, hqr]
      have hlt : ENNReal.ofReal a < ENNReal.ofReal b := (ENNReal.ofReal_lt_ofReal_iff hbpos).2 hab
      have hdiff : ENNReal.ofReal b - ENNReal.ofReal a = ENNReal.ofReal (b - a) := by
        rw [ENNReal.ofReal_sub _ ha]
      rw [← ENNReal.sub_mul (fun _ _ => ENNReal.coe_ne_top), hdiff, hba]
  · have hs : {z : ℂ | ‖z‖ ^ 2 > (1 - r) * (‖z‖ ^ 2 + q) ∧
        ‖z‖ ^ 2 + q < 1} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hcone, hball⟩
      have hz2 : ‖z‖ ^ 2 < 1 - q := by linarith
      have hcone' : (1 - r) * q < r * ‖z‖ ^ 2 := by nlinarith [hcone]
      have hball' : r * ‖z‖ ^ 2 < r * (1 - q) := mul_lt_mul_of_pos_left hz2 hr
      have hqr' : r ≤ q := le_of_not_gt hqr
      nlinarith [hcone', hball']
    rw [hs, measure_empty]
    have hnonpos : 1 - q / r ≤ 0 := by
      rw [sub_nonpos]
      have hqr' : r ≤ q := le_of_not_gt hqr
      exact (le_div_iff₀ hr).2 (by simpa using hqr')
    rw [ENNReal.ofReal_eq_zero.mpr hnonpos]
    simp

private lemma transverseSq_smul {n : ℕ} {r : ℝ} (hr : 0 < r) (y : Fin n → ℂ) :
    transverseSq ((Real.sqrt r)⁻¹ • y) = transverseSq y / r := by
  have hc : 0 ≤ (Real.sqrt r)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg r)
  have hnorm : ‖(Real.sqrt r)⁻¹‖ = (Real.sqrt r)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg hc]
  calc
    transverseSq ((Real.sqrt r)⁻¹ • y) =
        ∑ i, ((Real.sqrt r)⁻¹) ^ 2 * ‖y i‖ ^ 2 := by
      simp [transverseSq, Pi.smul_apply, mul_pow]
    _ = ((Real.sqrt r)⁻¹) ^ 2 * transverseSq y := by
      change (∑ i : Fin n, ((Real.sqrt r)⁻¹) ^ 2 * ‖y i‖ ^ 2) =
        ((Real.sqrt r)⁻¹) ^ 2 * ∑ i : Fin n, ‖y i‖ ^ 2
      exact (Finset.mul_sum _ _ _).symm
    _ = transverseSq y / r := by
      rw [inv_pow, Real.sq_sqrt hr.le, div_eq_mul_inv]
      ring

/-- Exact complex-coordinate cap volume in split coordinates. -/
theorem volume_productRadialCap {n : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    volume (productRadialCap n r) = ENNReal.ofReal (r ^ n) * volume (productBall n) := by
  have hcapMeas : MeasurableSet (productRadialCap n r) := by
    dsimp [productRadialCap, transverseSq]
    measurability
  have hballMeas : MeasurableSet (productBall n) := by
    dsimp [productBall, transverseSq]
    measurability
  have hdim : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    omega
  have hc : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hscale : |(((Real.sqrt r)⁻¹) ^ Module.finrank ℝ (Fin n → ℂ))⁻¹| = r ^ n := by
    rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos (inv_pos.mpr hc) _)), inv_pow, inv_inv,
      pow_mul, Real.sq_sqrt hr.le]
  have hmap : Measure.map (fun y : Fin n → ℂ => (Real.sqrt r)⁻¹ • y) volume =
      ENNReal.ofReal (r ^ n) • (volume : Measure (Fin n → ℂ)) := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero (ne_of_gt hc)), hscale]
  let f : (Fin n → ℂ) → ℝ≥0∞ := fun y =>
    volume {z : ℂ | ‖z‖ ^ 2 + transverseSq y < 1}
  have hf : Measurable f := by
    have hformula : f = fun y => ENNReal.ofReal (1 - transverseSq y) * (NNReal.pi : ℝ≥0∞) := by
      funext y
      exact volume_productBall_section n y
    rw [hformula]
    dsimp [transverseSq]
    fun_prop
  have hsec : ∀ y : Fin n → ℂ,
      volume {z : ℂ | ‖z‖ ^ 2 > (1 - r) * (‖z‖ ^ 2 + transverseSq y) ∧
        ‖z‖ ^ 2 + transverseSq y < 1} = f ((Real.sqrt r)⁻¹ • y) := by
    intro y
    dsimp [f]
    rw [volume_productCap_section hr hr1,
      volume_productBall_section n ((Real.sqrt r)⁻¹ • y), transverseSq_smul hr]
  have hballFubini : volume (productBall n) = ∫⁻ y, f y ∂(volume : Measure (Fin n → ℂ)) := by
    rw [Measure.volume_eq_prod ℂ (Fin n → ℂ), Measure.prod_apply_symm hballMeas]
    rfl
  calc
    volume (productRadialCap n r) =
        ∫⁻ y, volume ((fun z : ℂ => (z, y)) ⁻¹' productRadialCap n r)
          ∂(volume : Measure (Fin n → ℂ)) := by
      rw [Measure.volume_eq_prod ℂ (Fin n → ℂ), Measure.prod_apply_symm hcapMeas]
    _ = ∫⁻ y, f ((Real.sqrt r)⁻¹ • y) ∂(volume : Measure (Fin n → ℂ)) := by
      apply lintegral_congr
      intro y
      simpa [productRadialCap] using hsec y
    _ = ∫⁻ y, f y ∂Measure.map (fun y : Fin n → ℂ => (Real.sqrt r)⁻¹ • y) volume :=
      (MeasureTheory.lintegral_map hf (by fun_prop)).symm
    _ = ENNReal.ofReal (r ^ n) * ∫⁻ y, f y ∂(volume : Measure (Fin n → ℂ)) := by
      rw [hmap, MeasureTheory.lintegral_smul_measure]
      simp [smul_eq_mul]
    _ = ENNReal.ofReal (r ^ n) * volume (productBall n) := by rw [← hballFubini]

end

end Xyeorexa.CapLaw
