import XyeorexaFormalization.ObjectiveForm
/-! Evaluate the contracted necessary condition on an actual gradient eigenvector. -/
noncomputable section
open Matrix MeasureTheory
open scoped ComplexOrder
namespace Xyeorexa.HermitianAlgebra
variable {n : ℕ}

theorem evaluation {A B : Set (Ray (n+2))} {p q β : ℝ} (z : UnitVec (n+2))
    (h : (negHessian A B p q).PosSemidef)
    (ha : (grad A).toEuclideanLin z.val = ((-β:ℝ):ℂ) • z.val)
    (hb : inner ℂ z.val ((grad B).toEuclideanLin z.val) = ((-(p*β):ℝ):ℂ)) :
    0 ≤ -q * β^2 - 2*n*p*β := by
  have hs := (Matrix.isPositive_toEuclideanLin_iff.mpr
    (contracted_nonneg _ _ _ _ h)).re_inner_nonneg_right z.val
  have hz : inner ℂ z.val z.val = 1 := by
    rw [inner_self_eq_norm_sq_to_K, unit_norm]
    norm_num
  have haa : (grad A * grad A).toEuclideanLin z.val = ((-β:ℝ):ℂ) • ((-β:ℝ):ℂ) • z.val := by
    rw [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, ha, map_smul, ha]
  simp only [Matrix.toEuclideanLin.map_add, Matrix.toEuclideanLin.map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, haa, ha, inner_add_right, inner_smul_right,
    hb, hz, RCLike.re_to_complex] at hs
  push_cast at hs
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.one_re, Complex.one_im, Complex.sub_re,
    Complex.sub_im] at hs
  linarith

end Xyeorexa.HermitianAlgebra
