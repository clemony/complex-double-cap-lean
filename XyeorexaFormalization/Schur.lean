import XyeorexaFormalization.OuterVolume

/-! Compression and Schur estimates in a diagonal frame.
Test the quadratic inequality on one carefully chosen vector with no matrix inverse.
The test works also for singular transverse blocks.
-/
noncomputable section
open Set MeasureTheory
namespace Xyeorexa.Ellipsoid
variable {k : ℕ}

def tail (x : UnitVec (k+1)) (i : Fin k) : ℂ := x.val i.succ

def pairing (x : UnitVec (k+1)) (t : ℂ) (y : Fin k → ℂ) :=
  star (x.val 0) * t + ∑ j, star (tail x j) * y j

def penalty (s : Fin k → ℝ) (y : Fin k → ℂ) := ∑ j, s j * ‖y j‖^2

/-- ⟨u,diag(L,-s)u⟩ ≤ |⟨x,u⟩|² for every u=(t,y). -/
def Below (x : UnitVec (k+1)) (L : ℝ) (s : Fin k → ℝ) : Prop :=
  ∀ t y, L*‖t‖^2 ≤ ‖pairing x t y‖^2 + penalty s y

/-- diag(1,-s) is nonpositive on x-perp. -/
def Compressed (x : UnitVec (k+1)) (s : Fin k → ℝ) : Prop :=
  ∀ t y, pairing x t y = 0 → ‖t‖^2 ≤ penalty s y

def test (x : UnitVec (k+1)) (s : Fin k → ℝ) (j : Fin k) :=
  -(star (x.val 0) * tail x j) / (s j : ℂ)

theorem pairing_test (x : UnitVec (k+1)) (s : Fin k → ℝ) (t : ℂ) :
    pairing x t (test x s) = star (x.val 0) * (t - (energy s (tail x) : ℂ)) := by
  unfold pairing energy
  rw [mul_sub, sub_eq_add_neg, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : star (tail x i) * tail x i = (‖tail x i‖^2 : ℝ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [test, Complex.ofReal_div, ← h]
  ring

theorem penalty_test (x : UnitVec (k+1)) (s : Fin k → ℝ) :
    penalty s (test x s) = ‖x.val 0‖^2 * energy s (tail x) := by
  unfold penalty energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [test, norm_div, norm_neg, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    div_pow, mul_pow, sq_abs]
  by_cases h : s i = 0
  · simp [h]
  · field_simp

theorem below_schur {x : UnitVec (k+1)} {L : ℝ} {s : Fin k → ℝ}
    (hs : ∀ i, 0 ≤ s i) (h : Below x L s) :
    L * (1 + energy s (tail x)) ≤ ‖x.val 0‖^2 := by
  let q := energy s (tail x)
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hs i)
  have hv := h ((1+q : ℝ) : ℂ) (test x s)
  rw [pairing_test, penalty_test] at hv
  change L * ‖((1+q : ℝ) : ℂ)‖^2 ≤ ‖star (x.val 0) * (((1+q : ℝ) : ℂ) - (q : ℂ))‖^2 +
    ‖x.val 0‖^2 * q at hv
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_right, mul_one, norm_star] at hv
  apply le_of_mul_le_mul_right _ (show 0 < 1+q by positivity)
  change L * (1+q) * (1+q) ≤ _
  linarith

theorem compressed_schur {x : UnitVec (k+1)} {s : Fin k → ℝ}
    (h : Compressed x s) : energy s (tail x) ≤ ‖x.val 0‖^2 := by
  let q := energy s (tail x)
  have hv := h (q : ℂ) (test x s) (by rw [pairing_test]; simp [q])
  rw [penalty_test, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hv
  change q^2 ≤ ‖x.val 0‖^2 * q at hv
  change q ≤ _
  by_cases hq : 0 < q
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact hv) hq
  · exact (le_of_not_gt hq).trans (sq_nonneg _)

theorem compressed_zero {x : UnitVec (k+1)} {s : Fin k → ℝ}
    (h : Compressed x s) {i : Fin k} (hi : s i = 0) : tail x i = 0 := by
  let y : Fin k → ℂ := Pi.single i (-star (x.val 0))
  have he : pairing x (star (tail x i)) y = 0 := by
    simp [pairing, y, Pi.single_apply, mul_comm]
  have hp : penalty s y = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = i
    · simp [hj,hi]
    · simp [y,hj]
  have hv := h _ _ he
  rw [hp, norm_star] at hv
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (tail x i)])

theorem below_zero {x : UnitVec (k+1)} {L : ℝ} {s : Fin k → ℝ} (hL : 0 < L)
    (h : Below x L s) {i : Fin k} (hi : s i = 0) : tail x i = 0 := by
  have hc : Compressed x (fun i => s i / L) := by
    intro t y he
    have hv := h t y
    rw [he, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add] at hv
    have hp : penalty (fun i => s i / L) y = penalty s y / L := by
      simp only [penalty, Finset.sum_div, div_mul_eq_mul_div]
    rw [hp, le_div_iff₀ hL, mul_comm]
    exact hv
  exact compressed_zero hc (by simp [hi])

end Xyeorexa.Ellipsoid
