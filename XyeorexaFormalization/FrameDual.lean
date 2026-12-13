import Mathlib
/-! The completeness identity for a matrix sandwich implies reconstruction on
the trace-free subspace by exchanging two indices in its matrix coefficients. -/
noncomputable section
open Matrix
namespace Xyeorexa.HermitianAlgebra

theorem reconstruct_of_sandwich {d : ℕ} {ι : Type*} [Fintype ι]
    (H : ι → Matrix (Fin d) (Fin d) ℂ) (w : ι → ℂ)
    (hs : ∀ M : Matrix (Fin d) (Fin d) ℂ, (∑ i, w i • (H i * M * H i)) =
      (Matrix.trace M) • (1 : Matrix (Fin d) (Fin d) ℂ) - ((1 : ℂ) / (d : ℂ)) • M)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    (∑ i, (w i * Matrix.trace (H i * M)) • H i) =
      M - (Matrix.trace M / (d:ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext r s
  have hentry (b a : Fin d) :
      ∑ i, w i * (H i b a * H i r s) =
        (if a = r then (if b = s then 1 else 0) else 0) -
        ((1 : ℂ) / (d:ℂ)) * (if b = a ∧ s = r then 1 else 0) := by
    have he := congrArg (fun X : Matrix (Fin d) (Fin d) ℂ => X b s)
      (hs (Matrix.single a r 1))
    by_cases ha : r = a
    · subst a
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
        Matrix.trace, smul_eq_mul, ite_and, eq_comm, mul_ite, ite_mul] using he
    · simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
        Matrix.trace, smul_eq_mul, ite_and, eq_comm, mul_ite, ite_mul, ha, Ne.symm ha] using he
  have hterm (i : ι) :
      ((w i * Matrix.trace (H i * M)) • H i) r s =
        ∑ b, ∑ a, M a b * (w i * (H i b a * H i r s)) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [Matrix.sum_apply]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hsub (b : Fin d) :
      ∑ i, ∑ a, M a b * (w i * (H i b a * H i r s)) =
        ∑ a, M a b * (∑ i, w i * (H i b a * H i r s)) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  simp_rw [hsub, hentry]
  by_cases h : r = s
  · subst s
    simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Matrix.trace, mul_ite,
      smul_eq_mul]
    ring
  · simp [mul_ite, h, Ne.symm h]

end Xyeorexa.HermitianAlgebra
