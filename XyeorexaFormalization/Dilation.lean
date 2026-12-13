import XyeorexaFormalization.AxialDerivative
import XyeorexaFormalization.Variation

/-! Deduce the first derivative condition at a contact from feasibility of axial deformations. -/
noncomputable section
open MeasureTheory Set
namespace Xyeorexa
variable {d n : ℕ}

def axialArea (A : Set (Ray d)) (z : UnitVec d) (t : ℝ) :=
  ∫ x in ray ⁻¹' A, dilationDensity z t x ∂σ d

theorem axialArea_zero [NeZero d] (A : Set (Ray d)) (ha : MeasurableSet A) (z : UnitVec d) :
    axialArea A z 0 = (μ d).real A := by
  rw [← (ray_preserving d).measureReal_preimage ha.nullMeasurableSet]
  simp [axialArea, dilationDensity, dilationDenom]

theorem axialArea_image [NeZero d] (A : Set (Ray d)) (ha : MeasurableSet A) (z : UnitVec d)
    (t : ℝ) (T : Change d)
    (h : ∀ a, T a = a + (((Real.exp t - 1 : ℝ) : ℂ) * inner ℂ z.val a) • z.val)
    (hn : ∀ x : UnitVec d, ‖T x.val‖^2 = 1 + (Real.exp (2*t)-1)*overlap z x) :
    (μ d).real (rayTurn T '' A) = axialArea A z t := by
  rw [ray_jacobian _ _ ha, rank_one_det _ _ _ h, Complex.ofReal_sub, Complex.ofReal_one,
    add_sub_cancel, Complex.norm_real, Real.norm_eq_abs, sq_abs, show Real.exp t ^ 2 = Real.exp (2*t) by rw [two_mul, Real.exp_add, sq], axialArea,
    ← integral_const_mul]
  apply setIntegral_congr_fun (ray_continuous.measurable ha)
  intro x _
  simp only [dilationDensity, dilationDenom, inv_pow, pow_mul, hn, div_eq_mul_inv]

theorem contact_derivative (h : ℝ → ℝ) (A B : Set (Ray (n+2))) (hc : Contact n h A B)
    (z : UnitVec (n+2))
    (hm : ∀ t, axialArea B z (-t) + h (axialArea A z t) ≤
      (μ (n+2)).real B + h ((μ (n+2)).real A)) :
    axisMoment B z = deriv h ((μ (n+2)).real A) * axisMoment A z := by
  have ha := hc.maximum.1
  have hb := hc.maximum.2.1
  have h₁ : HasDerivAt (axialArea A z) (-axisMoment A z) 0 := dilation_integral A ha z
  have h₂ : HasDerivAt (axialArea B z) (-axisMoment B z) 0 := dilation_integral B hb z
  have h₃ := (hc.smooth.differentiableAt (by decide)).hasDerivAt.comp_of_eq 0 h₁
    (axialArea_zero A ha z).symm
  have h₄ := h₂.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (neg_zero.symm)
  have hmax : IsLocalMax (fun t => axialArea B z (-t) + h (axialArea A z t)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [neg_zero, axialArea_zero _ hb, axialArea_zero _ ha]
    exact hm t
  have hzero := hmax.hasDerivAt_eq_zero (h₄.add h₃)
  linarith

end Xyeorexa
