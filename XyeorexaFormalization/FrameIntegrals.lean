import XyeorexaFormalization.FrameDirections
/-! Coordinate evaluation commutes with the matrix-valued integrals. -/
noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Elementwise
namespace Xyeorexa.HermitianAlgebra

variable {d : ℕ}

def tracePair (H : CMat d) : CMat d →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => tr (H*M)
      map_add' := by intros; simp [tr, Matrix.mul_add]
      map_smul' := by intros; simp [tr, Matrix.trace_smul] }

theorem gradTerm_continuous : Continuous (gradTerm (d := d)) := by
  have hP : Continuous (fun x : UnitVec d => Matrix.of (projector x)) := by
    exact continuous_matrix (fun i j =>
      ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).star)
  unfold gradTerm
  exact (continuous_const (y := (2:ℂ))).smul (continuous_const.sub ((continuous_const (y := (d:ℂ))).smul hP))

def firstCoord (A : Set (Ray d)) (i : GenIndex d) := tr (gen i * grad A)

theorem firstCoord_eval [NeZero d] (A : Set (Ray d)) (c : GenIndex d → ℝ) :
    (∑ i, (c i:ℂ) * firstCoord A i) =
    ((∫ x in ray ⁻¹' A, dOne (direction c) x ∂σ d : ℝ) : ℂ) := by
  have hi := gradTerm_continuous.integrable_of_hasCompactSupport
    (μ := (σ d).restrict (ray ⁻¹' A)) (HasCompactSupport.of_compactSpace _)
  unfold firstCoord
  rw [direction_trace]
  refine ((tracePair (direction c)).integral_comp_comm hi).symm.trans ?_
  exact (integral_congr_ae (Eventually.of_forall (direction_dOne c))).trans
    (integral_ofReal (𝕜 := ℂ))

theorem grad_trace [NeZero d] (A : Set (Ray d)) : tr (grad A) = 0 := by
  have hi := gradTerm_continuous.integrable_of_hasCompactSupport
    (μ := (σ d).restrict (ray ⁻¹' A)) (HasCompactSupport.of_compactSpace _)
  rw [← Matrix.one_mul (grad A)]
  refine ((tracePair 1).integral_comp_comm hi).symm.trans ?_
  have he : ∀ x : UnitVec d, tracePair 1 (gradTerm x) = 0 := by
    intro x
    change tr (1 * gradTerm x) = 0
    rw [Matrix.one_mul, gradTerm]
    have hx : (Matrix.of (projector x)).trace = 1 := (projector_laws x).2
    rw [tr, trace_smul, trace_sub, trace_smul, hx, trace_one]
    simp
  exact (integral_congr_ae (Eventually.of_forall he)).trans (integral_zero _ _ )

theorem firstCoord_reconstruct [NeZero d] (A : Set (Ray d)) :
    coord (explicitFrame d) (firstCoord A) = grad A := by
  have h := (explicitFrame d).reconstruct (grad A)
  rw [grad_trace, zero_div, zero_smul, sub_zero] at h
  exact h

theorem hess_eval [NeZero d] (A : Set (Ray d)) (c : GenIndex d → ℝ) :
    testForm c (hess (explicitFrame d) A) =
      ((∫ x in ray ⁻¹' A, dTwo (direction c) x ∂σ d : ℝ) : ℂ) := by
  have hi := (hessTerm_cont (explicitFrame d)).integrable_of_hasCompactSupport
    (μ := (σ d).restrict (ray ⁻¹' A)) (HasCompactSupport.of_compactSpace _)
  refine ((testForm c).integral_comp_comm hi).symm.trans ?_
  exact (integral_congr_ae (Eventually.of_forall (direction_dTwo c))).trans
    (integral_ofReal (𝕜 := ℂ))

theorem hess_symm [NeZero d] (A : Set (Ray d)) (i j : GenIndex d) :
    hess (explicitFrame d) A i j = hess (explicitFrame d) A j i := by
  let F := explicitFrame d
  let e (i j : GenIndex d) : Matrix (GenIndex d) (GenIndex d) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Q => Q i j
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
  have hi := (hessTerm_cont F).integrable_of_hasCompactSupport
    (μ := (σ d).restrict (ray ⁻¹' A)) (HasCompactSupport.of_compactSpace _)
  change e i j (hess F A) = e j i (hess F A)
  refine ((e i j).integral_comp_comm hi).symm.trans (Eq.trans ?_ ((e j i).integral_comp_comm hi))
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change hessTerm F x i j = hessTerm F x j i
  simp only [hessTerm, of_apply, bCoeff]
  ring

end Xyeorexa.HermitianAlgebra
