import XyeorexaFormalization.HermitianFlow
import XyeorexaFormalization.IntegratedVariation
import XyeorexaFormalization.EigenEvaluation

/-! The entire negative objective Hessian is positive semidefinite at a contact. -/
noncomputable section
open MeasureTheory Matrix
open scoped ComplexOrder
namespace Xyeorexa.HermitianAlgebra
variable {d n : ℕ}

theorem volumeLine_image [NeZero d] (A : Set (Ray d)) (ha : MeasurableSet A)
    (H : CMat d) (h : H.IsHermitian) (ht : H.trace = 0) (t : ℝ) :
    (μ d).real (rayTurn (hermFlow H t) '' A) = volumeLine A H t := by
  rw [ray_jacobian _ A ha, hermFlow_det H h ht, norm_one, one_pow, one_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change ‖hermFlow H t x.val‖⁻¹ ^ (2*d) =
    ShadowVerification.Projective.flowDensity ((2*d:ℕ):ℝ) (realGen H) x.val t
  rw [hermFlow_apply, ShadowVerification.Projective.flowDensity_eq_inverse_norm_power]

theorem volume_image_derivs [NeZero d] (A : Set (Ray d)) (ha : MeasurableSet A)
    (H : CMat d) (h : H.IsHermitian) (ht : H.trace = 0) :
    TwoDerivs (fun t => (μ d).real (rayTurn (hermFlow H t) '' A))
      (firstMass A H) (secondMass A H) := by
  simp_rw [volumeLine_image _ ha H h ht]
  exact volumeLine_derivs A H h

theorem contact_psd {h : ℝ → ℝ} {A B : Set (Ray (n+2))}
    (hc : Contact n h A B) :
    (negHessian A B (deriv h ((μ (n+2)).real A))
      (deriv (deriv h) ((μ (n+2)).real A))).PosSemidef := by
  refine necessary_psd hc ?_
  intro c t
  have hA := hc.maximum.1
  have hB := hc.maximum.2.1
  have he := direction_hermitian c
  have ht := direction_traceless c
  rw [← volumeLine_image A hA _ he ht, ← volumeLine_image B hB _ he ht]
  exact hc.maximum.2.2.2 _ _
    (rayTurn_meas _ hA).nullMeasurableSet (rayTurn_meas _ hB).nullMeasurableSet
    (pair_zero_image _ _ (hermFlow_dual _ he t) hc.maximum.2.2.1)

end Xyeorexa.HermitianAlgebra
