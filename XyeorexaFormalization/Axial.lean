import XyeorexaFormalization.Projective
/-! Dilations along an arbitrary complex axis and their dual maps. -/
noncomputable section
namespace Xyeorexa
variable {d : ℕ}

def axialMap (z : UnitVec d) (t : ℝ) : Vec d →L[ℂ] Vec d :=
  ContinuousLinearMap.id ℂ (Vec d) +
    ((Real.exp t - 1 : ℝ) : ℂ) • (innerSL ℂ z.val).smulRight z.val

theorem axialMap_apply (z : UnitVec d) (t : ℝ) (a : Vec d) :
    axialMap z t a = a + (((Real.exp t - 1 : ℝ) : ℂ) * inner ℂ z.val a) • z.val := by
  rw [mul_smul]
  rfl

theorem axialMap_add (z : UnitVec d) (s t : ℝ) (a : Vec d) :
    axialMap z s (axialMap z t a) = axialMap z (s+t) a := by
  have hz : inner ℂ z.val z.val = 1 := by simp
  rw [axialMap_apply, axialMap_apply, axialMap_apply, inner_add_right, inner_smul_right,
    hz, Real.exp_add, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_one]
  module

theorem axialMap_zero (z : UnitVec d) (a : Vec d) : axialMap z 0 a = a := by simp [axialMap_apply]

theorem axialMap_symm (z : UnitVec d) (t : ℝ) (a b : Vec d) :
    inner ℂ (axialMap z t a) b = inner ℂ a (axialMap z t b) := by
  rw [axialMap_apply, axialMap_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm]
  ring

def axial (z : UnitVec d) (t : ℝ) : Change d where
  toFun := axialMap z t
  invFun := axialMap z (-t)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := fun a => by rw [axialMap_add, neg_add_cancel, axialMap_zero]
  right_inv := fun a => by rw [axialMap_add, add_neg_cancel, axialMap_zero]
  continuous_toFun := (axialMap z t).continuous
  continuous_invFun := (axialMap z (-t)).continuous

theorem axial_apply (z : UnitVec d) (t : ℝ) (a : Vec d) :
    axial z t a = a + (((Real.exp t - 1 : ℝ) : ℂ) * inner ℂ z.val a) • z.val :=
  axialMap_apply z t a

theorem axial_dual (z : UnitVec d) (t : ℝ) (a b : Vec d) :
    inner ℂ (axial z t a) (axial z (-t) b) = inner ℂ a b := by
  change inner ℂ (axialMap z t a) (axialMap z (-t) b) = _
  rw [axialMap_symm, axialMap_add, add_neg_cancel, axialMap_zero]

theorem axial_norm (z : UnitVec d) (t : ℝ) (x : UnitVec d) :
    ‖axial z t x.val‖^2 = 1 + (Real.exp (2*t)-1)*overlap z x := by
  have he : inner ℂ (axialMap z t x.val) (axialMap z t x.val) =
      ((1 + (Real.exp (2*t)-1)*overlap z x : ℝ) : ℂ) := by
    rw [axialMap_symm, axialMap_add, ← two_mul, axialMap_apply, inner_add_right,
      inner_smul_right, show inner ℂ x.val x.val = 1 by simp, ← inner_conj_symm x.val z.val,
      mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
    rfl
  rw [inner_self_eq_norm_sq_to_K] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact he

theorem axial_zero (z : UnitVec d) (a : Vec d) : axial z 0 a = a := axialMap_zero z a

end Xyeorexa
