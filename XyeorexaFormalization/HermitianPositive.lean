import XyeorexaFormalization.HermitianAlgebra
import XyeorexaFormalization.Rays
import Mathlib.Analysis.Matrix.Order

/-! Positivity of the weighted contraction, and the hypotheses of (1) for actual rays. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace Xyeorexa.HermitianAlgebra
variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem coord_adjoint (F : TraceFreeFrame d ι) (hF : ∀ i, (F.H i).IsHermitian)
    (hw : ∀ i, star (F.weight i) = F.weight i) (f : ι → ℂ) :
    coord F (fun i => star (f i)) = (coord F f)ᴴ := by
  unfold coord
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjTranspose_smul, star_mul, hw, (hF i).eq, mul_comm]

theorem contract_sum {κ : Type*} [Fintype κ] (F : TraceFreeFrame d ι)
    (Q : κ → ι → ι → ℂ) :
    contract F (fun i j => ∑ k, Q k i j) = ∑ k, contract F (Q k) := by
  classical
  have hs (s : Finset κ) : contract F (fun i j => ∑ k ∈ s, Q k i j) =
      ∑ k ∈ s, contract F (Q k) := by
    induction s using Finset.induction_on with
    | empty => simp [contract]
    | @insert k s hk ih => simp only [Finset.sum_insert hk, contract_add, ih]
  exact hs _

/-- Every positive semidefinite Hermitian coefficient matrix gives a positive
semidefinite contraction if the generating matrices are Hermitian and weights real. -/
theorem contract_positive (F : TraceFreeFrame d ι) (hF : ∀ i, (F.H i).IsHermitian)
    (hw : ∀ i, star (F.weight i) = F.weight i) (Q : Matrix ι ι ℂ) (hQ : Q.PosSemidef) :
    (contract F (fun i j => Q i j)).PosSemidef := by
  classical
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  rw [hB, Matrix.star_eq_conjTranspose]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [contract_sum F (fun k i j => star (B k i) * B k j)]
  apply Matrix.posSemidef_sum
  intro i _
  rw [contract_rankOne F (fun j => star (B i j)) (fun j => B i j),
    coord_adjoint F hF hw (fun j => B i j)]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem unit_dot (x : UnitVec d) : star x.val.ofLp ⬝ᵥ x.val.ofLp = 1 := by
  rw [dotProduct_comm]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq,
    unit_norm, one_pow, Complex.ofReal_one]

theorem projector_laws (x : UnitVec d) :
    let P : CMat d := Matrix.of (projector x)
    P * P = P ∧ tr P = 1 := by
  change vecMulVec x.val.ofLp (star x.val.ofLp) * vecMulVec x.val.ofLp (star x.val.ofLp) =
    vecMulVec x.val.ofLp (star x.val.ofLp) ∧
    Matrix.trace (vecMulVec x.val.ofLp (star x.val.ofLp)) = 1
  rw [vecMulVec_mul_vecMulVec, unit_dot, one_smul, trace_vecMulVec, dotProduct_comm, unit_dot]
  exact ⟨rfl,rfl⟩

theorem ray_hessian (F : TraceFreeFrame d ι) [NeZero d] (x : UnitVec d) :
    let P : CMat d := Matrix.of (projector x)
    ((4 : ℂ) * (d : ℂ)) •
      (((d : ℂ) + 1) • contract F (fun i j => aCoeff F P i * aCoeff F P j) -
        contract F (bCoeff F P)) =
      ((2 : ℂ) * ((d : ℂ) - 2)) • ((d : ℂ) • P - (1 : CMat d)) :=
  hessian_contraction F _ (projector_laws x).1 (projector_laws x).2 (NeZero.ne d)

end Xyeorexa.HermitianAlgebra
