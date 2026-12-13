import XyeorexaFormalization.FrameDual
import XyeorexaFormalization.HermitianPositive
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Xyeorexa.HermitianAlgebra
variable {d : ℕ}

abbrev GenIndex (d : ℕ) := (Fin d × Fin d) ⊕ (Fin d × Fin d)

def gen : GenIndex d → CMat d
  | .inl ij => centeredSym ij.1 ij.2
  | .inr ij => offSkew ij.1 ij.2

theorem gen_hermitian (a : GenIndex d) : (gen a).IsHermitian := by
  have h (i j : Fin d) : (E i j)ᴴ = E j i := by simp [E]
  rcases a with ⟨i,j⟩ | ⟨i,j⟩
  · by_cases he : i = j
    · simp [IsHermitian, gen, centeredSym, he, h, conjTranspose_smul]
      noncomm_ring
    · simp [IsHermitian, gen, centeredSym, he, offSym, h, add_comm]
  · simp [IsHermitian, gen, offSkew, conjTranspose_smul, h]
    module

theorem gen_traceless [NeZero d] (a : GenIndex d) : Matrix.trace (gen a) = 0 := by
  have h (i j : Fin d) : Matrix.trace (E i j) = if i = j then 1 else 0 := by
    simpa [E, Matrix.one_apply, eq_comm] using (Matrix.trace_single_mul i j (1 : ℂ) (1 : CMat d))
  rcases a with ⟨i,j⟩ | ⟨i,j⟩
  · by_cases he : i = j
    · simp only [gen, centeredSym, he, ↓reduceDIte, trace_smul, trace_sub, h, ite_true]
      simp
    · simp [gen, centeredSym, he, offSym, trace_add, h, Ne.symm he]
  · simp [gen, offSkew, trace_smul, trace_sub, h, eq_comm]

def genFrame (hs : ∀ M : CMat d, (∑ i, ∑ j,
    pairSandwichTerm M (centeredSym i j) (offSkew i j)) =
    tr M • (1 : CMat d) - ((1:ℂ)/d) • M) : TraceFreeFrame d (GenIndex d) := by
  have h (M : CMat d) :
      ∑ i : GenIndex d, ((1:ℂ)/4) • (gen i * M * gen i) =
        tr M • (1 : CMat d) - ((1:ℂ)/d) • M := by
    rw [← hs M, Fintype.sum_sum_type]
    simp only [Fintype.sum_prod_type, gen, pairSandwichTerm, smul_add, Finset.sum_add_distrib]
  exact ⟨gen, fun _ => (1:ℂ)/4, reconstruct_of_sandwich _ _ h, h⟩

/-- A concrete redundant frame. Zero and repeated generators are harmless. -/
def explicitFrame (d : ℕ) : TraceFreeFrame d (GenIndex d) :=
  genFrame centeredPair_sandwich

theorem explicit_positive (Q : Matrix (GenIndex d) (GenIndex d) ℂ) (hQ : Q.PosSemidef) :
    (contract (explicitFrame d) (fun i j => Q i j)).PosSemidef :=
  contract_positive _ gen_hermitian (by intro i; simp [explicitFrame,genFrame]) Q hQ

theorem explicit_contraction [NeZero d] (x : UnitVec d) :
    let P : CMat d := Matrix.of (projector x)
    let F := explicitFrame d
    ((4 : ℂ) * (d : ℂ)) •
      (((d : ℂ) + 1) • contract F (fun i j => aCoeff F P i * aCoeff F P j) -
        contract F (bCoeff F P)) =
      ((2 : ℂ) * ((d : ℂ) - 2)) • ((d : ℂ) • P - (1 : CMat d)) :=
  ray_hessian (explicitFrame d) x

end Xyeorexa.HermitianAlgebra
