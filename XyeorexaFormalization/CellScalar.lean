import Mathlib

namespace Xyeorexa.Cell

open scoped BigOperators

noncomputable section

/-- The normalized scalar volume profile in dimension `d = n + 1`. -/
def scalarProfile (n : ℕ) (m : ℝ) : ℝ :=
  ((Real.sqrt ((n : ℝ) + 1 - m) - Real.sqrt ((n : ℝ) * m)) /
    ((n : ℝ) + 1)) ^ 2

/-- The unique scalar parameter where the profile bound is attained, for `0 < m < 1`. -/
def scalarOptimizer (n : ℕ) (m : ℝ) : ℝ :=
  (m + Real.sqrt ((n : ℝ) + 1 - m) * Real.sqrt ((n : ℝ) * m)) /
    ((n : ℝ) + 1)

/-- AM-GM in the form used below: a product is bounded by the power of the mean. -/
lemma fin_prod_le_mean_pow {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    ∏ i, x i ≤ ((∑ i, x i) / (n : ℝ)) ^ n := by
  let w : Fin n → ℝ := fun _ => ((n : ℝ)⁻¹)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i hi
    dsimp [w]
    positivity
  have hw' : ∑ i ∈ Finset.univ, w i = 1 := by
    simp [w, Finset.sum_const, hnR.ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w x hw hw' (by
    intro i hi
    exact hx i)
  have hprod : 0 ≤ ∏ i, x i := Finset.prod_nonneg fun i hi => hx i
  have havg : 0 ≤ (∑ i, x i) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i hi => hx i) (le_of_lt hnR)
  have hroot : (∏ i, x i) ^ ((n : ℝ)⁻¹) ≤ (∑ i, x i) / (n : ℝ) := by
    have hrewrite : (∏ i, x i) ^ ((n : ℝ)⁻¹) = ∏ i, (x i) ^ w i := by
      rw [Real.finsetProd_rpow Finset.univ x (fun i hi => hx i) ((n : ℝ)⁻¹)]
    rw [hrewrite]
    have hsum : (∑ i ∈ Finset.univ, w i * x i) = (∑ i, x i) / (n : ℝ) := by
      calc
        ∑ i ∈ Finset.univ, w i * x i = (n : ℝ)⁻¹ * ∑ i, x i := by
          simp [w, ← Finset.mul_sum]
        _ = (∑ i, x i) / (n : ℝ) := by rw [div_eq_mul_inv]; ring
    rw [← hsum]
    exact hgm
  have hpow' := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hroot n
  have hleft : ((∏ i, x i) ^ ((n : ℝ)⁻¹)) ^ n = ∏ i, x i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod]
    simp [hnR.ne']
  simpa [hleft] using hpow'

/-- The exact square gap for the scalar optimization, stated in the manuscript's `m` variable. -/
theorem scalar_gap {n : ℕ} (hn : 0 < n) {m x : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    scalarProfile n m * (((n : ℝ) + 1) * x - m) - (1 - x) * (x - m) =
      (x - scalarOptimizer n m) ^ 2 := by
  let d : ℝ := (n : ℝ) + 1
  let a : ℝ := Real.sqrt (d - m)
  let b : ℝ := Real.sqrt ((n : ℝ) * m)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hdne : d ≠ 0 := ne_of_gt hdpos
  have hdm : 0 ≤ d - m := by dsimp [d]; nlinarith
  have hnm : 0 ≤ (n : ℝ) * m := mul_nonneg hn0 hm0
  have ha : a ^ 2 = d - m := by
    dsimp [a]
    rw [Real.sq_sqrt hdm]
  have hb : b ^ 2 = (n : ℝ) * m := by
    dsimp [b]
    rw [Real.sq_sqrt hnm]
  have hcoef : d * ((a - b) / d) ^ 2 - 1 - m = -2 * ((m + a * b) / d) := by
    field_simp [hdne]
    dsimp [d] at *
    nlinarith [ha, hb]
  have hconst : m * (1 - ((a - b) / d) ^ 2) = ((m + a * b) / d) ^ 2 := by
    field_simp [hdne]
    dsimp [d] at *
    nlinarith [ha, hb]
  dsimp [scalarProfile, scalarOptimizer]
  change ((a - b) / d) ^ 2 * (d * x - m) - (1 - x) * (x - m) =
    (x - ((m + a * b) / d)) ^ 2
  rw [show ((a - b) / d) ^ 2 * (d * x - m) - (1 - x) * (x - m) =
      x ^ 2 + (d * ((a - b) / d) ^ 2 - 1 - m) * x + m * (1 - ((a - b) / d) ^ 2) by ring]
  rw [hcoef, hconst]
  ring

/-- The scalar factor is bounded by the sharp profile, also for the limiting case `m = 0`. -/
theorem scalar_factor_le_profile {n : ℕ} (hn : 0 < n) {m x : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hxm : m ≤ x) (_hx1 : x ≤ 1) (hx0 : 0 < x) :
    ((1 - x) * (x - m)) / (((n : ℝ) + 1) * x - m) ≤ scalarProfile n m := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < ((n : ℝ) + 1) * x - m := by nlinarith
  have hgap := scalar_gap (n := n) (m := m) (x := x) hn hm0 hm1
  apply (div_le_iff₀ hden).2
  nlinarith [sq_nonneg (x - scalarOptimizer n m)]

/-- Equality in the scalar profile bound holds exactly at the optimizer. -/
theorem scalar_factor_eq_profile_iff {n : ℕ} (hn : 0 < n) {m x : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hxm : m ≤ x) (hx1 : x ≤ 1) (hx0 : 0 < x) :
    ((1 - x) * (x - m)) / (((n : ℝ) + 1) * x - m) = scalarProfile n m ↔
      x = scalarOptimizer n m := by
  have hden : 0 < ((n : ℝ) + 1) * x - m := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  constructor
  · intro heq
    have hmul : (1 - x) * (x - m) =
        scalarProfile n m * (((n : ℝ) + 1) * x - m) := by
      apply (div_eq_iff hden.ne').mp at heq
      nlinarith
    have hsq : (x - scalarOptimizer n m) ^ 2 = 0 := by
      have hg := scalar_gap (n := n) (m := m) (x := x) hn hm0 hm1
      nlinarith
    have hz : x - scalarOptimizer n m = 0 := by nlinarith
    exact sub_eq_zero.mp hz
  · intro heq
    subst x
    apply (div_eq_iff hden.ne').2
    have hg := scalar_gap (n := n) (m := m) (x := scalarOptimizer n m) hn hm0 hm1
    nlinarith

/-- For positive `m`, the scalar optimizer is interior and uniquely specified by the equality
parameter in the exact square gap. -/
theorem scalar_optimizer_interior {n : ℕ} (hn : 0 < n) {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) :
    m < scalarOptimizer n m ∧ scalarOptimizer n m < 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let d : ℝ := (n : ℝ) + 1
  let a : ℝ := Real.sqrt (d - m)
  let b : ℝ := Real.sqrt ((n : ℝ) * m)
  have hd : 0 < d := by dsimp [d]; positivity
  have ha : 0 < a := by
    dsimp [a]
    apply Real.sqrt_pos.2
    dsimp [d]
    nlinarith
  have hb : 0 < b := by
    dsimp [b]
    apply Real.sqrt_pos.2
    positivity
  have ha2 : a ^ 2 = d - m := by
    dsimp [a]
    rw [Real.sq_sqrt (by dsimp [d]; nlinarith)]
  have hb2 : b ^ 2 = (n : ℝ) * m := by
    dsimp [b]
    rw [Real.sq_sqrt (mul_nonneg (le_of_lt hnR) hm0.le)]
  have hab : a * b = Real.sqrt ((n : ℝ) * m * (d - m)) := by
    rw [Real.sqrt_mul (by positivity)]
    dsimp [a, b]
    ring
  have hopt : scalarOptimizer n m = (m + a * b) / d := by
    dsimp [scalarOptimizer, d, a, b]
  rw [hopt]
  constructor
  · have hdiff : (m + a * b) - d * m = b * (a - b) := by
      rw [show b * (a - b) = a * b - b ^ 2 by ring, hb2]
      dsimp [d]
      nlinarith [ha2]
    have hargs : (n : ℝ) * m < d - m := by
      dsimp [d]
      have hfactor : 0 < (n : ℝ) * (1 - m) := mul_pos hnR (by linarith)
      nlinarith
    have hba : b < a := by
      dsimp [a, b]
      exact Real.sqrt_lt_sqrt (mul_nonneg (le_of_lt hnR) hm0.le) hargs
    have hstrict : 0 < b * (a - b) := mul_pos hb (sub_pos.mpr hba)
    apply (lt_div_iff₀ hd).2
    nlinarith [hdiff, hstrict]
  · have hdiff : d - (m + a * b) = a * (a - b) := by
      rw [show a * (a - b) = a ^ 2 - a * b by ring, ha2]
      dsimp [d]
      nlinarith [hb2]
    have hargs : (n : ℝ) * m < d - m := by
      dsimp [d]
      have hfactor : 0 < (n : ℝ) * (1 - m) := mul_pos hnR (by linarith)
      nlinarith
    have hba : b < a := by
      dsimp [a, b]
      exact Real.sqrt_lt_sqrt (mul_nonneg (le_of_lt hnR) hm0.le) hargs
    have hstrict : 0 < a * (a - b) := mul_pos ha (sub_pos.mpr hba)
    apply (div_lt_one hd).2
    nlinarith [hdiff, hstrict]

/-- The optimizer has the manuscript's single-radical expression in the original mass variable. -/
theorem scalarOptimizer_eq_radical {n : ℕ} {m : ℝ}
    (hm0 : 0 ≤ m) (_hm1 : m ≤ 1) :
    scalarOptimizer n m =
      (m + Real.sqrt ((n : ℝ) * m * ((n : ℝ) + 1 - m))) / ((n : ℝ) + 1) := by
  have hnm : 0 ≤ (n : ℝ) * m := mul_nonneg (Nat.cast_nonneg n) hm0
  dsimp [scalarOptimizer]
  have hswap : Real.sqrt ((n : ℝ) + 1 - m) * Real.sqrt ((n : ℝ) * m) =
      Real.sqrt ((n : ℝ) * m) * Real.sqrt ((n : ℝ) + 1 - m) := by ring
  rw [hswap, ← Real.sqrt_mul hnm]

/-- The equal transverse radius corresponding to the sharp scalar optimizer. -/
def scalarRadius (n : ℕ) (m : ℝ) : ℝ :=
  (scalarOptimizer n m - m) / (n : ℝ)

/-- Multiplying the tangent inequality for `s ↦ s/(s+λ)` gives the finite product bound.
This is the concavity step behind the Haar-volume estimate. -/
theorem product_ratio_bound {n : ℕ} (hn : 0 < n) {x : ℝ} (s : Fin n → ℝ)
    (hx : 0 < x) (hs : ∀ i, 0 ≤ s i) :
    ∏ i, (s i / (s i + x)) ≤
      ((∑ i, s i) / ((∑ i, s i) + (n : ℝ) * x)) ^ n := by
  let a : ℝ := (∑ i, s i) / (n : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : (∑ i, s i) = (n : ℝ) * a := by
    dsimp [a]
    field_simp [hnR.ne']
  have ha : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (Finset.sum_nonneg fun i hi => hs i) (le_of_lt hnR)
  have hden : 0 < a + x := by linarith
  have hfac : ∀ i, s i / (s i + x) ≤ (a ^ 2 + x * s i) / (a + x) ^ 2 := by
    intro i
    have hsi : 0 ≤ s i := hs i
    have hsiDen : 0 < s i + x := by linarith
    rw [div_le_iff₀ hsiDen]
    have hsq : 0 ≤ x * (s i - a) ^ 2 := mul_nonneg hx.le (sq_nonneg _)
    field_simp [ne_of_gt hden]
    nlinarith
  have hprodTan : ∏ i, (s i / (s i + x)) ≤
      ∏ i, ((a ^ 2 + x * s i) / (a + x) ^ 2) := by
    exact Finset.prod_le_prod₀
      (fun i hi => div_nonneg (hs i) (le_of_lt (by have := hs i; linarith)))
      (fun i hi => hfac i)
  have htanNonneg : ∀ i, 0 ≤ (a ^ 2 + x * s i) / (a + x) ^ 2 := by
    intro i
    apply div_nonneg
    · exact add_nonneg (sq_nonneg a) (mul_nonneg hx.le (hs i))
    · exact sq_nonneg (a + x)
  have hsumTan : ∑ i, ((a ^ 2 + x * s i) / (a + x) ^ 2) =
      (n : ℝ) * (a / (a + x)) := by
    have hnum : (∑ i : Fin n, (a ^ 2 + x * s i)) =
        (n : ℝ) * a ^ 2 + x * (∑ i, s i) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    calc
      ∑ i, ((a ^ 2 + x * s i) / (a + x) ^ 2) =
          (∑ i : Fin n, (a ^ 2 + x * s i)) / (a + x) ^ 2 := by rw [Finset.sum_div]
      _ = (n : ℝ) * (a / (a + x)) := by
        rw [hnum, hS]
        field_simp [ne_of_gt hden]
  have hmean :
      (∑ i, ((a ^ 2 + x * s i) / (a + x) ^ 2)) / (n : ℝ) = a / (a + x) := by
    rw [hsumTan]
    field_simp [hnR.ne']
  have htanMean := fin_prod_le_mean_pow hn
    (fun i => (a ^ 2 + x * s i) / (a + x) ^ 2) htanNonneg
  have htanBound : ∏ i, ((a ^ 2 + x * s i) / (a + x) ^ 2) ≤
      (a / (a + x)) ^ n := by
    rw [hmean] at htanMean
    exact htanMean
  have hresult := hprodTan.trans htanBound
  have hratio : a / (a + x) = (∑ i, s i) / ((∑ i, s i) + (n : ℝ) * x) := by
    dsimp [a]
    field_simp [hnR.ne', ne_of_gt hden]
  rw [hratio] at hresult
  exact hresult

/-- The full volume product bound under the Schur-complement budget `∑ sᵢ ≤ x - m`. -/
theorem full_product_bound {n : ℕ} (hn : 0 < n) {m x : ℝ} (s : Fin n → ℝ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hxm : m ≤ x) (hx1 : x ≤ 1) (hx0 : 0 < x)
    (hs : ∀ i, 0 ≤ s i) (hsum : ∑ i, s i ≤ x - m) :
    ∏ i, ((1 - x) * s i / (s i + x)) ≤ (scalarProfile n m) ^ n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let S : ℝ := ∑ i, s i
  have hS0 : 0 ≤ S := by dsimp [S]; exact Finset.sum_nonneg fun i hi => hs i
  have hden0 : 0 < S + (n : ℝ) * x := by
    have hnx : 0 < (n : ℝ) * x := mul_pos hnR hx0
    dsimp [S]
    nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun i hi => hs i)]
  have hden1 : 0 < ((n : ℝ) + 1) * x - m := by nlinarith
  have hratio : S / (S + (n : ℝ) * x) ≤
      (x - m) / (((n : ℝ) + 1) * x - m) := by
    rw [div_le_div_iff₀ hden0 hden1]
    have hdiff : 0 ≤ (n : ℝ) * x * ((x - m) - S) :=
      mul_nonneg (mul_nonneg hnR.le hx0.le) (by linarith)
    dsimp [S] at *
    nlinarith [hdiff]
  have hratioBase : ∏ i, (s i / (s i + x)) ≤
      (S / (S + (n : ℝ) * x)) ^ n := by
    simpa [S] using product_ratio_bound hn s hx0 hs
  have hratioPow : ∏ i, (s i / (s i + x)) ≤
      ((x - m) / (((n : ℝ) + 1) * x - m)) ^ n :=
    hratioBase.trans (pow_le_pow_left₀ (div_nonneg hS0 (le_of_lt hden0)) hratio n)
  have hprodFactor : ∏ i, ((1 - x) * s i / (s i + x)) =
      (1 - x) ^ n * ∏ i, (s i / (s i + x)) := by
    calc
      ∏ i, ((1 - x) * s i / (s i + x)) =
          ∏ i, ((1 - x) * (s i / (s i + x))) := by
            refine Finset.prod_congr rfl ?_
            intro i hi
            rw [mul_div_assoc]
      _ = (∏ i : Fin n, (1 - x)) * ∏ i, (s i / (s i + x)) := by
            rw [Finset.prod_mul_distrib]
      _ = (1 - x) ^ n * ∏ i, (s i / (s i + x)) := by simp
  rw [hprodFactor]
  have hfactorNonneg : 0 ≤ 1 - x := by linarith
  have hscalar := scalar_factor_le_profile hn hm0 hm1 hxm hx1 hx0
  have hscalarNonneg : 0 ≤ ((1 - x) * (x - m)) / (((n : ℝ) + 1) * x - m) :=
    div_nonneg (mul_nonneg hfactorNonneg (sub_nonneg.mpr hxm)) (le_of_lt hden1)
  calc
    (1 - x) ^ n * ∏ i, (s i / (s i + x)) ≤
        (1 - x) ^ n * ((x - m) / (((n : ℝ) + 1) * x - m)) ^ n :=
      mul_le_mul_of_nonneg_left hratioPow (pow_nonneg hfactorNonneg n)
    _ = (((1 - x) * (x - m)) / (((n : ℝ) + 1) * x - m)) ^ n := by
      rw [← mul_pow]
      ring
    _ ≤ (scalarProfile n m) ^ n := pow_le_pow_left₀ hscalarNonneg hscalar n

/-- At the optimizer, equal transverse radii attain the sharp scalar-product bound. -/
theorem full_product_bound_sharp {n : ℕ} (hn : 0 < n) {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) :
    ∃ x, ∃ s : Fin n → ℝ, x = scalarOptimizer n m ∧
      (∀ i, s i = scalarRadius n m) ∧
      ∏ i, ((1 - x) * s i / (s i + x)) = (scalarProfile n m) ^ n := by
  refine ⟨scalarOptimizer n m, fun _ => scalarRadius n m, rfl, fun _ => rfl, ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hinterior := scalar_optimizer_interior hn hm0 hm1
  have hden : 0 < ((n : ℝ) + 1) * scalarOptimizer n m - m := by nlinarith
  have hscalar :
      ((1 - scalarOptimizer n m) * (scalarOptimizer n m - m)) /
        (((n : ℝ) + 1) * scalarOptimizer n m - m) = scalarProfile n m :=
    (scalar_factor_eq_profile_iff hn hm0.le hm1.le hinterior.1.le hinterior.2.le
      (lt_trans hm0 hinterior.1)).2 rfl
  have hfactor : ∀ _i : Fin n,
      ((1 - scalarOptimizer n m) * scalarRadius n m /
        (scalarRadius n m + scalarOptimizer n m)) = scalarProfile n m := by
    intro _i
    have hradius : scalarRadius n m =
        (scalarOptimizer n m - m) / (n : ℝ) := rfl
    rw [hradius]
    have hsum : ((scalarOptimizer n m - m) / (n : ℝ)) + scalarOptimizer n m =
        (((n : ℝ) + 1) * scalarOptimizer n m - m) / (n : ℝ) := by
      field_simp [hnR.ne']
      ring
    rw [hsum]
    field_simp [hnR.ne', hden.ne']
    simpa [mul_comm] using hscalar
  calc
    ∏ i, ((1 - scalarOptimizer n m) * scalarRadius n m /
      (scalarRadius n m + scalarOptimizer n m)) =
        ∏ i : Fin n, scalarProfile n m :=
      Finset.prod_congr rfl (fun i hi => hfactor i)
    _ = (scalarProfile n m) ^ n := by simp

/-- A normalized transverse budget of one gives the endpoint product `d⁻ⁿ`. -/
theorem normalized_endpoint_product {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hsum : ∑ i, r i ≤ 1) :
    ∏ i, (r i / (1 + r i)) ≤ ((n : ℝ) + 1)⁻¹ ^ n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hfac : ∀ i,
      r i / (1 + r i) ≤ (1 + (n : ℝ) ^ 2 * r i) / ((n : ℝ) + 1) ^ 2 := by
    intro i
    have hden₁ : 0 < 1 + r i := by linarith [hr i]
    rw [div_le_div_iff₀ hden₁ (sq_pos_of_pos hden)]
    have hsq : 0 ≤ (1 - (n : ℝ) * r i) ^ 2 := sq_nonneg _
    nlinarith
  have hprodTan : ∏ i, (r i / (1 + r i)) ≤
      ∏ i, ((1 + (n : ℝ) ^ 2 * r i) / ((n : ℝ) + 1) ^ 2) :=
    Finset.prod_le_prod₀ (fun i hi => div_nonneg (hr i) (by linarith [hr i]))
      (fun i hi => hfac i)
  have htanNonneg : ∀ i,
      0 ≤ (1 + (n : ℝ) ^ 2 * r i) / ((n : ℝ) + 1) ^ 2 := by
    intro i
    apply div_nonneg
    · exact add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (hr i))
    · positivity
  have hnum : (∑ i : Fin n, (1 + (n : ℝ) ^ 2 * r i)) ≤
      (n : ℝ) * ((n : ℝ) + 1) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    nlinarith
  have hsumTan' :
      ∑ i, ((1 + (n : ℝ) ^ 2 * r i) / ((n : ℝ) + 1) ^ 2) ≤
        (n : ℝ) / ((n : ℝ) + 1) := by
    calc
      ∑ i, ((1 + (n : ℝ) ^ 2 * r i) / ((n : ℝ) + 1) ^ 2) =
          (∑ i : Fin n, (1 + (n : ℝ) ^ 2 * r i)) / ((n : ℝ) + 1) ^ 2 := by
            rw [Finset.sum_div]
      _ ≤ (n : ℝ) / ((n : ℝ) + 1) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hden) hden]
            nlinarith [hnum]
  have hsumTan :
      (∑ i, ((1 + (n : ℝ) ^ 2 * r i) / ((n : ℝ) + 1) ^ 2)) / (n : ℝ) ≤
        ((n : ℝ) + 1)⁻¹ := by
    rw [div_le_iff₀ hnR]
    simpa [one_div, div_eq_mul_inv, mul_comm] using hsumTan'
  have hmean := fin_prod_le_mean_pow hn
    (fun i => (1 + (n : ℝ) ^ 2 * r i) / ((n : ℝ) + 1) ^ 2) htanNonneg
  have hmeanNonneg :
      0 ≤ (∑ i, ((1 + (n : ℝ) ^ 2 * r i) / ((n : ℝ) + 1) ^ 2)) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i hi => htanNonneg i) (le_of_lt hnR)
  exact hprodTan.trans (hmean.trans (pow_le_pow_left₀ hmeanNonneg hsumTan n))

/-- Equal normalized radii realize the endpoint product. -/
theorem normalized_endpoint_product_sharp {n : ℕ} (hn : 0 < n) :
    ∏ _i : Fin n, (((n : ℝ)⁻¹) / (1 + (n : ℝ)⁻¹)) = ((n : ℝ) + 1)⁻¹ ^ n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfactor : ∀ _i : Fin n,
      ((n : ℝ)⁻¹) / (1 + (n : ℝ)⁻¹) = ((n : ℝ) + 1)⁻¹ := by
    intro _i
    field_simp [hnR.ne']
  calc
    ∏ _i : Fin n, (((n : ℝ)⁻¹) / (1 + (n : ℝ)⁻¹)) =
        ∏ i : Fin n, ((n : ℝ) + 1)⁻¹ :=
      Finset.prod_congr rfl (fun i hi => hfactor i)
    _ = ((n : ℝ) + 1)⁻¹ ^ n := by simp

/-- The profile vanishes at the one-point endpoint. -/
theorem scalarProfile_one {n : ℕ} : scalarProfile n 1 = 0 := by
  simp [scalarProfile]

/-- The scalar optimizer reaches the endpoint `x = 1` when `m = 1`. -/
theorem scalarOptimizer_one {n : ℕ} (hn : 0 < n) : scalarOptimizer n 1 = 1 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  dsimp [scalarOptimizer]
  rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, mul_one]
  have hsquare : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := by
    nlinarith [Real.sq_sqrt hn0]
  rw [hsquare]
  field_simp
  ring

/-- The zero-mass limiting profile and optimizer. -/
theorem scalarProfile_zero {n : ℕ} :
    scalarProfile n 0 = ((n : ℝ) + 1)⁻¹ := by
  have hnonneg : 0 ≤ (n : ℝ) + 1 := by positivity
  have hsquare : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hnonneg
  dsimp [scalarProfile]
  simp only [sub_zero, mul_zero, Real.sqrt_zero]
  rw [div_pow, hsquare]
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  field_simp [ne_of_gt hpos]

theorem scalarOptimizer_zero {n : ℕ} : scalarOptimizer n 0 = 0 := by
  simp [scalarOptimizer]

end
end Xyeorexa.Cell

