import XyeorexaFormalization.FrameIntegrals
import XyeorexaFormalization.SecondTest

/-! Negative second variation of the paired objective and its exact matrix contraction. -/
noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Elementwise ComplexOrder Topology
namespace Xyeorexa.HermitianAlgebra

variable {d : ℕ} [NeZero d]
def firstMass (A : Set (Ray d)) (H : CMat d) :=
  ∫ x in ray ⁻¹' A, dOne H x ∂σ d

def secondMass (A : Set (Ray d)) (H : CMat d) :=
  ∫ x in ray ⁻¹' A, dTwo H x ∂σ d

def negHessian (A B : Set (Ray d)) (p q : ℝ) : Matrix (GenIndex d) (GenIndex d) ℂ :=
  ((-q:ℝ):ℂ) • (Matrix.of fun i j => firstCoord A i * firstCoord A j) +
    ((-p:ℝ):ℂ) • hess (explicitFrame d) A + (-1:ℂ) • hess (explicitFrame d) B

theorem negHessian_symm (A B : Set (Ray d)) (p q : ℝ) (i j : GenIndex d) :
    negHessian A B p q i j = negHessian A B p q j i := by
  simp only [negHessian, Matrix.add_apply, Matrix.smul_apply, of_apply]
  rw [hess_symm A i j, hess_symm B i j, mul_comm (firstCoord A i)]

theorem negHessian_test (A B : Set (Ray d)) (p q : ℝ) (c : GenIndex d → ℝ) :
    testForm c (negHessian A B p q) =
      ((-(secondMass B (direction c) +
        (q * firstMass A (direction c)^2 + p * secondMass A (direction c))) : ℝ) : ℂ) := by
  rw [negHessian, map_add, map_add, map_smul, map_smul, map_smul, testForm_rank,
    firstCoord_eval, hess_eval, hess_eval]
  simp only [firstMass, secondMass, smul_eq_mul]
  push_cast
  ring

theorem negHessian_contract (A B : Set (Ray d)) (p q : ℝ) :
    contraction (explicitFrame d) (negHessian A B p q) =
      ((-q:ℝ):ℂ) • (grad A * grad A) +
      ((p:ℂ) * ((d:ℂ)-2)) • grad A + ((d:ℂ)-2) • grad B := by
  have he : contraction (explicitFrame d) (Matrix.of fun i j => firstCoord A i * firstCoord A j) =
      grad A * grad A := by
    exact (contract_rankOne (explicitFrame d) (firstCoord A) (firstCoord A)).trans
      (by rw [firstCoord_reconstruct])
  rw [negHessian, map_add, map_add, map_smul, map_smul, map_smul, he, explicit_integral,
    explicit_integral, Complex.ofReal_neg]
  module

theorem test_at_maximum {f g h : ℝ → ℝ} {a b : ℝ} {u v w z : ℝ}
    (hf : TwoDerivs f u v) (hg : TwoDerivs g w z) (ha : f 0 = a) (hb : g 0 = b)
    (hh : ContDiffAt ℝ 2 h a) (hm : ∀ t, g (-t) + h (f t) ≤ b + h a) :
    z + (deriv (deriv h) a * u^2 + deriv h a * v) ≤ 0 := by
  subst a b
  apply (hg.reverse.add (hf.compose hh)).nonpos
  refine Eventually.of_forall fun t => ?_
  simpa only [neg_zero] using hm t

theorem negHessian_psd (A B : Set (Ray d)) (p q : ℝ)
    (h : ∀ c : GenIndex d → ℝ, secondMass B (direction c) +
      (q * firstMass A (direction c)^2 + p * secondMass A (direction c)) ≤ 0) :
    (negHessian A B p q).PosSemidef := by
  apply psd_of_real_tests _ (negHessian_symm A B p q)
  intro c
  rw [negHessian_test, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨neg_nonneg.mpr (h c),rfl⟩

theorem contracted_nonneg (A B : Set (Ray d)) (p q : ℝ)
    (h : (negHessian A B p q).PosSemidef) :
    (((-q:ℝ):ℂ) • (grad A * grad A) +
      ((p:ℂ) * ((d:ℂ)-2)) • grad A + ((d:ℂ)-2) • grad B).PosSemidef := by
  rw [← negHessian_contract]
  exact explicit_positive _ h

end Xyeorexa.HermitianAlgebra
