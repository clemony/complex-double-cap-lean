import XyeorexaFormalization.RealTest
/-! The frame Hessian on arbitrary real combinations of its Hermitian directions. -/
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise
namespace Xyeorexa.HermitianAlgebra
variable {d : ℕ}

def direction (c : GenIndex d → ℝ) : CMat d :=
  ∑ i, (c i:ℂ) • gen i

theorem direction_hermitian (c : GenIndex d → ℝ) : (direction c).IsHermitian := by
  change (direction c)ᴴ = direction c
  rw [direction, conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (gen_hermitian i).smul (show IsSelfAdjoint (c i:ℂ) by simp [IsSelfAdjoint])

theorem direction_traceless [NeZero d] (c : GenIndex d → ℝ) : (direction c).trace = 0 := by
  simp [direction, Matrix.trace_sum, Matrix.trace_smul, gen_traceless]

theorem direction_trace (c : GenIndex d → ℝ) (P : CMat d) :
    ∑ i, (c i:ℂ) * tr (gen i * P) = tr (direction c * P) := by
  simp only [direction, tr, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]

private theorem direction_b_raw (c : GenIndex d → ℝ) (P : CMat d) :
    (∑ i, ∑ j, ((c i:ℂ) * (c j:ℂ)) * tr (P * gen i * gen j)) =
      tr (direction c ^ 2 * P) := by
  unfold tr
  rw [trace_mul_comm, pow_two, ← Matrix.mul_assoc]
  unfold direction
  rw [Matrix.mul_sum _ _ P, Matrix.sum_mul, trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  ring

theorem direction_b (c : GenIndex d → ℝ) (P : CMat d) :
    testForm c (Matrix.of (bCoeff (explicitFrame d) P)) = tr (direction c ^ 2 * P) := by
  let t (i j : GenIndex d) := ((c i:ℂ) * (c j:ℂ)) * tr (P * gen i * gen j)
  have he : (∑ i, ∑ j, t j i) = tr (direction c ^ 2 * P) := by
    rw [Finset.sum_comm]
    exact direction_b_raw c P
  have he' : (∑ i, ∑ j, t i j) = tr (direction c ^ 2 * P) := direction_b_raw c P
  calc
    _ = ((∑ i, ∑ j, t i j) + (∑ i, ∑ j, t j i))/2 := by
      simp only [testForm_apply, Matrix.of_apply, bCoeff, ← Finset.sum_add_distrib,
        Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (c i:ℂ) * c j * ((tr (P * gen i * gen j) + tr (P * gen j * gen i))/2) =
        (t i j + t j i)/2
      dsimp [t]
      ring
    _ = _ := by rw [he, he']; ring

theorem direction_hess_term (c : GenIndex d → ℝ) (x : UnitVec d) :
    let P := Matrix.of (projector x)
    testForm c (hessTerm (explicitFrame d) x) =
      (4*(d:ℂ)) * (((d:ℂ)+1) * tr (direction c * P)^2 - tr (direction c^2 * P)) := by
  intro P
  let a := aCoeff (explicitFrame d) P
  have he : hessTerm (explicitFrame d) x =
      (4*(d:ℂ)) • (((d:ℂ)+1) • (Matrix.of fun i j => a i * a j) +
        (-1:ℂ) • Matrix.of (bCoeff (explicitFrame d) P)) := rfl
  rw [he, map_smul, map_add, map_smul, map_smul, testForm_rank, direction_b, ← direction_trace]
  simp only [smul_eq_mul, neg_one_mul, sub_eq_add_neg]
  rfl

theorem trace_projector (H : CMat d) (x : UnitVec d) :
    tr (H * Matrix.of (projector x)) = inner ℂ x.val (H.toEuclideanLin x.val) := by
  change trace (H * vecMulVec x.val.ofLp (star x.val.ofLp)) = _
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

def axisValue (H : CMat d) (x : UnitVec d) : ℝ :=
  (inner ℂ x.val (H.toEuclideanLin x.val)).re

theorem axisValue_coe (H : CMat d) (h : H.IsHermitian) (x : UnitVec d) :
    (axisValue H x : ℂ) = tr (H * Matrix.of (projector x)) := by
  rw [trace_projector]
  simpa only [RCLike.re_to_complex, Complex.coe_algebraMap, axisValue] using
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).coe_re_inner_self_apply x.val

def dOne (H : CMat d) (x : UnitVec d) : ℝ := -(2*(d:ℝ))*axisValue H x

def dTwo (H : CMat d) (x : UnitVec d) : ℝ :=
  2*(d:ℝ)*(2*d+2)*(axisValue H x)^2 - 2*(2*d)*axisValue (H^2) x

theorem direction_dTwo (c : GenIndex d → ℝ) (x : UnitVec d) :
    testForm c (hessTerm (explicitFrame d) x) = (dTwo (direction c) x : ℂ) := by
  rw [direction_hess_term, dTwo]
  push_cast
  rw [axisValue_coe _ (direction_hermitian c), axisValue_coe _ ((direction_hermitian c).pow 2)]
  ring

theorem direction_dOne [NeZero d] (c : GenIndex d → ℝ) (x : UnitVec d) :
    tr (direction c * gradTerm x) = (dOne (direction c) x : ℂ) := by
  rw [dOne]
  push_cast
  rw [axisValue_coe _ (direction_hermitian c)]
  simp only [gradTerm, tr, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
    trace_smul, trace_sub, smul_eq_mul, direction_traceless]
  ring

end Xyeorexa.HermitianAlgebra
