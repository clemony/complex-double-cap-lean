import XyeorexaFormalization.BornBound
import XyeorexaFormalization.ExclusionCone
import Mathlib.Tactic

noncomputable section
open Matrix
open scoped ComplexOrder Matrix
namespace Xyeorexa

def functionalRepresenter {d : ℕ} (L : Mat d →ₗ[ℝ] ℝ) : Mat d :=
  Matrix.of fun j i =>
    (L (Matrix.single i j (1 : ℂ)) : ℂ) -
      Complex.I * (L (Matrix.single i j Complex.I) : ℂ)

lemma single_complex_decomposition {d : ℕ} (i j : Fin d) (z : ℂ) :
    Matrix.single i j z =
      (z.re : ℝ) • Matrix.single i j (1 : ℂ) +
        (z.im : ℝ) • Matrix.single i j Complex.I := by
  rw [Matrix.smul_single, Matrix.smul_single, ← Matrix.single_add]
  congr 1
  simp [Algebra.smul_def, Complex.re_add_im]

lemma functionalRepresenter_trace {d : ℕ} (L : Mat d →ₗ[ℝ] ℝ) (X : Mat d) :
    L X = (Matrix.trace (functionalRepresenter L * X)).re := by
  have hL : L X = ∑ j, ∑ i,
      ((X i j).re * L (Matrix.single i j (1 : ℂ)) +
        (X i j).im * L (Matrix.single i j Complex.I)) := by
    calc
      L X = L (∑ i, ∑ j, Matrix.single i j (X i j)) :=
        congrArg L (Matrix.matrix_eq_sum_single X)
      _ = ∑ i, ∑ j, L (Matrix.single i j (X i j)) := by simp only [map_sum]
      _ = ∑ i, ∑ j,
          ((X i j).re * L (Matrix.single i j (1 : ℂ)) +
            (X i j).im * L (Matrix.single i j Complex.I)) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [single_complex_decomposition, map_add, map_smul, map_smul]
          simp [smul_eq_mul]
      _ = ∑ j, ∑ i,
          ((X i j).re * L (Matrix.single i j (1 : ℂ)) +
            (X i j).im * L (Matrix.single i j Complex.I)) := by rw [Finset.sum_comm]
  have htrace : (Matrix.trace (functionalRepresenter L * X)).re =
      ∑ j, ∑ i,
        ((X i j).re * L (Matrix.single i j (1 : ℂ)) +
          (X i j).im * L (Matrix.single i j Complex.I)) := by
    simp [functionalRepresenter, Matrix.trace, Matrix.mul_apply, Matrix.of_apply,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_comm]
  rw [hL, htrace]

lemma functionalRepresenter_hermitian_pairing {d : ℕ} (M X : Mat d)
    (hX : X.IsHermitian) :
    (Matrix.trace (Exclusion.symPart M * X)).re = (Matrix.trace (M * X)).re := by
  have hstar : Matrix.trace (Mᴴ * X) = star (Matrix.trace (M * X)) := by
    calc
      Matrix.trace (Mᴴ * X) = Matrix.trace (X * Mᴴ) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Xᴴ * Mᴴ) :=
        congrArg (fun A : Mat d => Matrix.trace (A * Mᴴ)) hX.eq.symm
      _ = Matrix.trace ((M * X)ᴴ) := by rw [conjTranspose_mul]
      _ = star (Matrix.trace (M * X)) := Matrix.trace_conjTranspose _
  have htrace : Matrix.trace (Exclusion.symPart M * X) =
      (1 / 2 : ℂ) * (Matrix.trace (M * X) + Matrix.trace (Mᴴ * X)) := by
    rw [Exclusion.symPart, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.add_mul, Matrix.trace_add]
    simp [Algebra.smul_def]
  rw [htrace, hstar]
  simp only [Complex.mul_re, Complex.add_re, Complex.star_def]
  rw [Complex.conj_re]
  norm_num
  ring

theorem hermitian_representation {d : ℕ} (L : Mat d →ₗ[ℝ] ℝ) :
    ∃ Y : Mat d, Y.IsHermitian ∧ Y.trace.re = L 1 ∧
      ∀ u : Vec d, (inner ℂ u (Y.toEuclideanLin u)).re =
        L (Matrix.vecMulVec u.ofLp (star u.ofLp)) := by
  let M := functionalRepresenter L
  let Y := Exclusion.symPart M
  refine ⟨Y, Exclusion.symPart_hermitian M, ?_, ?_⟩
  · dsimp [Y]
    rw [← Matrix.mul_one (Exclusion.symPart M)]
    rw [functionalRepresenter_hermitian_pairing M 1 isHermitian_one]
    exact (functionalRepresenter_trace L 1).symm
  · intro u
    let Q : Mat d := Matrix.vecMulVec u.ofLp (star u.ofLp)
    have hQ : Q.IsHermitian := by
      change Qᴴ = Q
      simp [Q]
    have hinner : inner ℂ u (Y.toEuclideanLin u) = Matrix.trace (Y * Q) := by
      simp [Q, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
    rw [hinner]
    dsimp [Y]
    rw [functionalRepresenter_hermitian_pairing M Q hQ]
    exact (functionalRepresenter_trace L Q).symm

end Xyeorexa
end
