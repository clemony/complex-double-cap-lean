import XyeorexaFormalization.Integrated
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Real directional tests suffice to establish positivity of the complex symmetric array. -/
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder
namespace Xyeorexa.HermitianAlgebra
variable {ι : Type*} [Fintype ι]

def testForm (c : ι → ℝ) : Matrix ι ι ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Q => ∑ i, ∑ j, ((c i:ℂ) * (c j:ℂ)) * Q i j
      map_add' := by
        intro Q R
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a Q
        simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring }

theorem testForm_apply (c : ι → ℝ) (Q : Matrix ι ι ℂ) :
    testForm c Q = ∑ i, ∑ j, ((c i:ℂ) * (c j:ℂ)) * Q i j := rfl

theorem testForm_rank (c : ι → ℝ) (u : ι → ℂ) :
    testForm c (Matrix.of fun i j => u i * u j) = (∑ i, (c i:ℂ) * u i)^2 := by
  rw [testForm_apply, pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.of_apply]
  ring

theorem testForm_complex (Q : Matrix ι ι ℂ) (hs : ∀ i j, Q i j = Q j i) (v : ι → ℂ) :
    star v ⬝ᵥ (Q *ᵥ v) =
      testForm (fun i => (v i).re) Q + testForm (fun i => (v i).im) Q := by
  let t (i j : ι) := star (v i) * (Q i j * v j)
  have h : star v ⬝ᵥ (Q *ᵥ v) = ∑ i, ∑ j, t i j := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, t]
  rw [h]
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [two_mul]
  have he : (∑ i, ∑ j, t i j) = ∑ i, ∑ j, t j i := Finset.sum_comm
  conv_lhs => rhs; rw [he]
  simp only [testForm_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [t]
  rw [hs j i]
  apply Complex.ext <;> simp <;> ring

theorem psd_of_real_tests [DecidableEq ι] (Q : Matrix ι ι ℂ)
    (hs : ∀ i j, Q i j = Q j i) (ht : ∀ c : ι → ℝ, 0 ≤ testForm c Q) :
    Q.PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff, LinearMap.isPositive_iff_complex]
  intro x
  have h : 0 ≤ inner ℂ x (Q.toEuclideanLin x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      dotProduct_comm, testForm_complex Q hs]
    exact add_nonneg (ht _) (ht _)
  have hk := Complex.nonneg_iff.mp h
  rw [← inner_conj_symm]
  simp only [RCLike.re_to_complex, Complex.conj_re]
  exact ⟨Complex.ext (by simp only [Complex.ofReal_re, Complex.conj_re])
    (by simp only [Complex.ofReal_im, Complex.conj_im, ← hk.2, neg_zero]), hk.1⟩

end Xyeorexa.HermitianAlgebra
