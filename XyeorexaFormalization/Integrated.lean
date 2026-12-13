import XyeorexaFormalization.Generators
/-!
The integrals in equation (1) use actual complex projectors and normalized surface area.
This module proves the contraction of these integral formulas. Identifying the
second integral with a second derivative is a distinct analytical question.
-/
noncomputable section
open MeasureTheory Matrix
open scoped Matrix.Norms.Elementwise
namespace Xyeorexa.HermitianAlgebra
variable {d : ℕ} {ι : Type*} [Fintype ι]

def contraction (F : TraceFreeFrame d ι) : Matrix ι ι ℂ →L[ℂ] CMat d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Q => contract F (fun i j => Q i j)
      map_add' := fun _ _ => contract_add F _ _
      map_smul' := fun c _ => contract_smul F c _ }

def gradTerm (x : UnitVec d) : CMat d :=
  (2:ℂ) • ((1 : CMat d) - (d:ℂ) • Matrix.of (projector x))

def hessTerm (F : TraceFreeFrame d ι) (x : UnitVec d) : Matrix ι ι ℂ :=
  let P := Matrix.of (projector x)
  Matrix.of fun i j => (4*(d:ℂ)) * (((d:ℂ)+1)* (aCoeff F P i * aCoeff F P j) +
    (-1:ℂ) * bCoeff F P i j)

theorem hessTerm_cont (F : TraceFreeFrame d ι) : Continuous (hessTerm F) := by
  have hP : Continuous (fun x : UnitVec d => Matrix.of (projector x)) := by
    exact continuous_matrix (fun i j =>
      ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).star)
  apply continuous_matrix
  intro i j
  dsimp only [hessTerm, Matrix.of_apply, aCoeff, bCoeff, tr]
  have h (i : ι) : Continuous (fun x : UnitVec d =>
      Matrix.trace (F.H i * Matrix.of (projector x))) :=
    (continuous_const.mul hP).matrix_trace
  have k (i j : ι) : Continuous (fun x : UnitVec d =>
      Matrix.trace (Matrix.of (projector x) * F.H i * F.H j)) :=
    ((hP.mul continuous_const).mul continuous_const).matrix_trace
  exact continuous_const.mul ((continuous_const.mul ((h i).mul (h j))).add
    (continuous_const.mul (((k i j).add (k j i)).div_const _)))

variable [NeZero d]

theorem pointwise (F : TraceFreeFrame d ι) (x : UnitVec d) :
    contraction F (hessTerm F x) = (-((d:ℂ)-2)) • gradTerm x := by
  let P := Matrix.of (projector x)
  change contract F (fun i j => (4*(d:ℂ)) * (((d:ℂ)+1)* (aCoeff F P i * aCoeff F P j) +
    (-1:ℂ) * bCoeff F P i j)) = _
  rw [contract_smul, contract_add, contract_smul, contract_smul, neg_one_smul, ← sub_eq_add_neg]
  apply (ray_hessian F x).trans
  unfold gradTerm
  module

def grad (A : Set (Ray d)) := ∫ x in ray ⁻¹' A, gradTerm x ∂σ d
def hess (F : TraceFreeFrame d ι) (A : Set (Ray d)) :=
  ∫ x in ray ⁻¹' A, hessTerm F x ∂σ d

theorem integrated_contraction (F : TraceFreeFrame d ι) (A : Set (Ray d)) :
    contraction F (hess F A) = (-((d:ℂ)-2)) • grad A := by
  have hi := (hessTerm_cont F).integrable_of_hasCompactSupport
    (μ := (σ d).restrict (ray ⁻¹' A)) (HasCompactSupport.of_compactSpace _)
  unfold grad hess
  refine ((contraction F).integral_comp_comm hi).symm.trans ?_
  refine Eq.trans ?_ (integral_smul (-((d:ℂ)-2)) (@gradTerm d))
  exact integral_congr_ae (Filter.Eventually.of_forall (pointwise F))

theorem explicit_integral (A : Set (Ray d)) :
    contraction (explicitFrame d) (hess (explicitFrame d) A) = (-((d:ℂ)-2)) • grad A :=
  integrated_contraction _ A

end Xyeorexa.HermitianAlgebra
