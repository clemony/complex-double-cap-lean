import XyeorexaFormalization.HermitianFlow
import XyeorexaFormalization.FrameDirections
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Decomposition of tangent operators into Hermitian and skew parts -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Matrix BigOperators

namespace Xyeorexa.HermitianAlgebra

variable {d : ℕ}

/-- The adjoint-skew condition on a complex-linear operator. -/
def IsSkewAdjoint (K : Vec d →L[ℂ] Vec d) : Prop := star K = -K

theorem exp_smul_skewAdjoint_unitary (K : Vec d →L[ℂ] Vec d)
    (hK : IsSkewAdjoint K) (t : ℝ) : NormedSpace.exp (t • K) ∈ unitary (Vec d →L[ℂ] Vec d) := by
  let : NormedAlgebra ℚ (Vec d →L[ℂ] Vec d) := .restrictScalars ℚ ℂ _
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  rw [show t • K = (t : ℂ) • K by rfl, star_smul]
  rw [show star (t : ℂ) = (t : ℂ) by simp, hK]
  exact smul_neg (t : ℂ) K

private def clmMatrix (A : Vec d →L[ℂ] Vec d) : CMat d :=
  (Matrix.toEuclideanLin (m := Fin d) (n := Fin d) (𝕜 := ℂ)).symm A.toLinearMap

private theorem complexGen_clmMatrix (A : Vec d →L[ℂ] Vec d) :
    complexGen (clmMatrix A) = A := by
  have hEq : Matrix.toEuclideanLin (m := Fin d) (n := Fin d) (𝕜 := ℂ)
      (clmMatrix A) = A.toLinearMap :=
    (Matrix.toEuclideanLin (m := Fin d) (n := Fin d) (𝕜 := ℂ)).apply_symm_apply A.toLinearMap
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun F : Vec d →ₗ[ℂ] Vec d => F x) hEq

private theorem complexGen_sub (A B : CMat d) :
    complexGen (A - B) = complexGen A - complexGen B := by
  ext x
  simp [complexGen]

private theorem complexGen_smul (c : ℂ) (A : CMat d) :
    complexGen (c • A) = c • complexGen A := by
  ext x
  simp [complexGen]

private theorem complexGen_real_smul (c : ℝ) (A : CMat d) :
    complexGen (c • A) = c • complexGen A := by
  ext x
  simp [complexGen, Matrix.smul_mulVec, Complex.real_smul]

private theorem complexGen_one :
    complexGen (1 : CMat d) = (1 : Vec d →L[ℂ] Vec d) := by
  ext x i
  simp [complexGen]

private def hermitianPart (X : Vec d →L[ℂ] Vec d) : Vec d →L[ℂ] Vec d :=
  ((1 / 2 : ℝ) : ℂ) • (X + star X)

private def skewPart (X : Vec d →L[ℂ] Vec d) : Vec d →L[ℂ] Vec d :=
  ((1 / 2 : ℝ) : ℂ) • (X - star X)

private theorem hermitianPart_selfAdjoint (X : Vec d →L[ℂ] Vec d) :
    IsSelfAdjoint (hermitianPart X) := by
  unfold IsSelfAdjoint hermitianPart
  rw [star_smul]
  rw [show star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp]
  have hs : star (X + star X) = X + star X := by
    change ContinuousLinearMap.adjoint (X + ContinuousLinearMap.adjoint X) = _
    rw [ContinuousLinearMap.adjoint.map_add, ContinuousLinearMap.adjoint_adjoint]
    module
  rw [hs]

private theorem skewPart_skewAdjoint (X : Vec d →L[ℂ] Vec d) :
    IsSkewAdjoint (skewPart X) := by
  unfold IsSkewAdjoint skewPart
  rw [star_smul]
  rw [show star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp]
  have hs : star (X - star X) = -(X - star X) := by
    change ContinuousLinearMap.adjoint (X - ContinuousLinearMap.adjoint X) = _
    rw [ContinuousLinearMap.adjoint.map_sub, ContinuousLinearMap.adjoint_adjoint]
    module
  rw [hs]
  module

private theorem clmMatrix_hermitian (A : Vec d →L[ℂ] Vec d)
    (hA : IsSelfAdjoint A) : (clmMatrix A).IsHermitian := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  have hEq : Matrix.toEuclideanLin (m := Fin d) (n := Fin d) (𝕜 := ℂ)
      (clmMatrix A) = A.toLinearMap :=
    (Matrix.toEuclideanLin (m := Fin d) (n := Fin d) (𝕜 := ℂ)).apply_symm_apply A.toLinearMap
  rw [hEq]
  exact IsSelfAdjoint.isSymmetric hA

private theorem trace_eq_real_of_hermitian (A : CMat d) (hA : A.IsHermitian) :
    Matrix.trace A = ((Matrix.trace A).re : ℂ) := by
  have hstar : star (Matrix.trace A) = Matrix.trace A := by
    rw [← Matrix.trace_conjTranspose, hA]
  have him : (Matrix.trace A).im = 0 := by
    have h := congrArg Complex.im hstar
    have hs : -(Matrix.trace A).im = (Matrix.trace A).im := by simpa using h
    linarith
  apply Complex.ext
  · rfl
  · simpa using him

private theorem scalar_trace_identity [NeZero d] (A : CMat d)
    (hA : A.IsHermitian) (c : ℝ) (hc : c = (Matrix.trace A).re / (d : ℝ)) :
    (c : ℂ) * (d : ℂ) = Matrix.trace A := by
  rw [trace_eq_real_of_hermitian A hA]
  rw [hc]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  exact_mod_cast div_mul_cancel₀ (Matrix.trace A).re hd

private theorem trace_sub_real_identity [NeZero d] (A : CMat d)
    (hA : A.IsHermitian) (c : ℝ) (hc : c = (Matrix.trace A).re / (d : ℝ)) :
    Matrix.trace (A - (c : ℂ) • (1 : CMat d)) = 0 := by
  have hc' := scalar_trace_identity A hA c hc
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  rw [Fintype.card_fin]
  rw [hc']
  ring

private theorem complex_eq_re_of_star_eq (z : ℂ) (hz : star z = z) :
    z = (z.re : ℂ) := by
  have him : z.im = 0 := by
    have h := congrArg Complex.im hz
    have h' : -z.im = z.im := by simpa using h
    linarith
  apply Complex.ext
  · rfl
  · simpa using him

private theorem trace_mul_real_of_hermitian (A B : CMat d)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Matrix.trace (A * B) = ((Matrix.trace (A * B)).re : ℂ) := by
  have hstar : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    calc
      star (Matrix.trace (A * B)) = Matrix.trace ((A * B)ᴴ) := by
        rw [← Matrix.trace_conjTranspose]
      _ = Matrix.trace (B * A) := by
        rw [Matrix.conjTranspose_mul, hB, hA]
      _ = Matrix.trace (A * B) := Matrix.trace_mul_comm _ _
  exact complex_eq_re_of_star_eq _ hstar

/-- The real frame directions span all trace-free Hermitian matrices. -/
theorem tracelessHermitian_eq_direction [NeZero d] (H : CMat d)
    (hH : H.IsHermitian) (htr : Matrix.trace H = 0) :
    ∃ b : GenIndex d → ℝ, H = direction b := by
  let b : GenIndex d → ℝ := fun i => ((Matrix.trace (gen i * H)).re / 4)
  have hrec :
      (∑ i : GenIndex d, (((1 : ℂ) / 4) * Matrix.trace (gen i * H)) • gen i) = H := by
    simpa [explicitFrame, genFrame, tr, htr] using (explicitFrame d).reconstruct H
  have hcoef (i : GenIndex d) :
      (b i : ℂ) = ((1 : ℂ) / 4) * Matrix.trace (gen i * H) := by
    have hreal := trace_mul_real_of_hermitian (gen i) H (gen_hermitian i) hH
    dsimp [b]
    rw [hreal]
    simp only [Complex.ofReal_re]
    push_cast
    ring
  refine ⟨b, ?_⟩
  unfold direction
  calc
    H = ∑ i : GenIndex d, (((1 : ℂ) / 4) * Matrix.trace (gen i * H)) • gen i := hrec.symm
    _ = ∑ i : GenIndex d, (b i : ℂ) • gen i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hcoef i]

/-- Every complex-linear tangent operator is a trace-free Hermitian generator, a
skew-adjoint operator, and a real scalar operator. -/
theorem tangent_decomposition [NeZero d] (X : Vec d →L[ℂ] Vec d) :
    ∃ (H : CMat d) (K : Vec d →L[ℂ] Vec d) (c : ℝ),
      H.IsHermitian ∧ Matrix.trace H = 0 ∧ IsSkewAdjoint K ∧
        X = complexGen H + K + c • (1 : Vec d →L[ℂ] Vec d) := by
  let S := hermitianPart X
  let K := skewPart X
  let A := clmMatrix S
  let c : ℝ := (Matrix.trace A).re / (d : ℝ)
  let H := A - (c : ℂ) • (1 : CMat d)
  have hS : IsSelfAdjoint S := by exact hermitianPart_selfAdjoint X
  have hA : A.IsHermitian := clmMatrix_hermitian S hS
  have hK : IsSkewAdjoint K := skewPart_skewAdjoint X
  have hH : H.IsHermitian := by
    change (A - (c : ℂ) • (1 : CMat d))ᴴ = A - (c : ℂ) • (1 : CMat d)
    rw [conjTranspose_sub, hA, conjTranspose_smul, conjTranspose_one]
    simp
  have htr : Matrix.trace H = 0 := by
    exact trace_sub_real_identity A hA c rfl
  have hgen : complexGen H = S - c • (1 : Vec d →L[ℂ] Vec d) := by
    dsimp [H]
    rw [complexGen_sub, complexGen_clmMatrix, complexGen_real_smul, complexGen_one]
  have hsum : X = S + K := by
    dsimp [S, K, hermitianPart, skewPart]
    module
  refine ⟨H, K, c, hH, htr, hK, ?_⟩
  rw [hgen]
  calc
    X = S + K := hsum
    _ = S - c • (1 : Vec d →L[ℂ] Vec d) + K + c • (1 : Vec d →L[ℂ] Vec d) := by
      module

end Xyeorexa.HermitianAlgebra
