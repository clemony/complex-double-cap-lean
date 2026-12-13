import XyeorexaFormalization.Projective

noncomputable section
open MeasureTheory Set
namespace Xyeorexa

abbrev EndC (d : ℕ) := Vec d →L[ℂ] Vec d

def massFn {d : ℕ} (A : Set (Ray d)) (T : EndC d) : ℝ :=
  (∫ x in ray ⁻¹' A, ‖T x.val‖⁻¹ ^ (2*d) ∂σ d) /
    (∫ x, ‖T x.val‖⁻¹ ^ (2*d) ∂σ d)

theorem massFn_apply {d : ℕ} [NeZero d] (A : Set (Ray d))
    (ha : MeasurableSet A) (T : Change d) :
    massFn A T.toContinuousLinearMap = (μ d).real (rayTurn T '' A) := by
  let c : ℝ := ‖LinearMap.det (T : Vec d →ₗ[ℂ] Vec d)‖ ^ 2
  let N : ℝ := ∫ x in ray ⁻¹' A, ‖T x.val‖⁻¹ ^ (2*d) ∂σ d
  let D : ℝ := ∫ x, ‖T x.val‖⁻¹ ^ (2*d) ∂σ d
  have hdet : LinearMap.det (T : Vec d →ₗ[ℂ] Vec d) =
      (T.toLinearEquiv.det : ℂ) := by
    simpa using (LinearEquiv.coe_det T.toLinearEquiv).symm
  have hc : c ≠ 0 := by
    dsimp [c]
    apply pow_ne_zero
    apply norm_ne_zero_iff.mpr
    rw [hdet]
    exact T.toLinearEquiv.det.ne_zero
  have hA : (μ d).real (rayTurn T '' A) = c * N := by
    simpa [c, N] using ray_jacobian T A ha
  have huniv : rayTurn T '' (Set.univ : Set (Ray d)) = Set.univ :=
    Set.image_univ_of_surjective (rayHomeo T).surjective
  have hD : D = c⁻¹ := by
    have hjac := ray_jacobian T (Set.univ : Set (Ray d)) MeasurableSet.univ
    have hCD : c * D = 1 := by
      simpa [c, D, huniv] using hjac.symm
    calc
      D = 1 * D := by simp
      _ = (c⁻¹ * c) * D := by rw [inv_mul_cancel₀ hc]
      _ = c⁻¹ * (c * D) := by ring
      _ = c⁻¹ := by rw [hCD]; simp
  change N / D = (μ d).real (rayTurn T '' A)
  rw [hD]
  calc
    _ = c * N := by field_simp [hc]
    _ = (μ d).real (rayTurn T '' A) := hA.symm

end Xyeorexa
end
