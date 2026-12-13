import XyeorexaFormalization.HermitianPositive
import XyeorexaFormalization.Projective
import XyeorexaFormalization.Moment
import XyeorexaFormalization.Upstream.CompactParametricIntegral
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Differentiating the exact Haar mass after an axial dilation. -/
noncomputable section
open MeasureTheory Set Matrix
namespace Xyeorexa
variable {d : ℕ}

theorem rank_one_det (z : UnitVec d) (c : ℂ) (T : Change d)
    (h : ∀ x, T x = x + (c * inner ℂ z.val x) • z.val) :
    LinearMap.det (T : Vec d →ₗ[ℂ] Vec d) = 1 + c := by
  let b := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
  have he : LinearMap.toMatrix b b (T : Vec d →ₗ[ℂ] Vec d) =
      1 + replicateCol Unit (c • z.val.ofLp) * replicateRow Unit (star z.val.ofLp) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    unfold b
    rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    change T (EuclideanSpace.single j 1) i = _
    rw [h, EuclideanSpace.inner_single_right]
    simp [Matrix.mul_apply, Matrix.one_apply, PiLp.single_apply, eq_comm]
    ring
  rw [← LinearMap.det_toMatrix b, he, det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, HermitianAlgebra.unit_dot, smul_eq_mul, mul_one]

def dilationDenom (z : UnitVec d) (t : ℝ) (x : UnitVec d) :=
  1 + (Real.exp (2*t)-1)*overlap z x

def dilationDensity (z : UnitVec d) (t : ℝ) (x : UnitVec d) :=
  Real.exp (2*t) / dilationDenom z t x ^ d

def dilationDeriv (z : UnitVec d) (t : ℝ) (x : UnitVec d) :=
  let e := Real.exp (2*t)
  let q := dilationDenom z t x
  (e*2*q^d - e*((d:ℝ)*q^(d-1)*(e*2*overlap z x))) / (q^d)^2

theorem dilation_pos (z x : UnitVec d) (t : ℝ) : 0 < dilationDenom z t x := by
  unfold dilationDenom
  rcases (overlap_le z x).eq_or_lt with h|h
  · rw [h, mul_one, add_sub_cancel]
    exact Real.exp_pos _
  · have h₀ : 0 ≤ overlap z x := sq_nonneg _
    nlinarith [mul_nonneg (Real.exp_pos (2*t)).le h₀]

theorem dilation_diff (z x : UnitVec d) (t : ℝ) :
    HasDerivAt (fun s => dilationDensity z s x) (dilationDeriv z t x) t := by
  have e : HasDerivAt (fun s => Real.exp (2*s)) (Real.exp (2*t)*2) t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).exp
  have hq : HasDerivAt (fun s => dilationDenom z s x)
      (Real.exp (2*t)*2*overlap z x) t :=
    ((e.sub_const 1).mul_const (overlap z x)).const_add 1
  exact e.div (hq.pow d) (pow_ne_zero _ (dilation_pos z x t).ne')

variable [NeZero d]

theorem dilation_integral (A : Set (Ray d)) (ha : MeasurableSet A) (z : UnitVec d) :
    HasDerivAt (fun t => ∫ x in ray ⁻¹' A, dilationDensity z t x ∂σ d) (-axisMoment A z) 0 := by
  have hq : Continuous (fun p : ℝ × UnitVec d => dilationDenom z p.1 p.2) := by
    unfold dilationDenom
    have h := (overlap_cont z).comp (continuous_snd (X := ℝ))
    fun_prop
  have hf : Continuous (fun p : ℝ × UnitVec d => dilationDensity z p.1 p.2) :=
    (by fun_prop : Continuous (fun p : ℝ × UnitVec d => Real.exp (2*p.1))).div
      (hq.pow _) (fun p => pow_ne_zero _ (dilation_pos z p.2 p.1).ne')
  have hg : Continuous (fun p : ℝ × UnitVec d => dilationDeriv z p.1 p.2) := by
    have ho : Continuous (fun p : ℝ × UnitVec d => overlap z p.2) := (overlap_cont z).comp continuous_snd
    have he : Continuous (fun p : ℝ × UnitVec d => Real.exp (2*p.1)) := by fun_prop
    exact (((he.mul continuous_const).mul (hq.pow d)).sub
      (he.mul ((continuous_const.mul (hq.pow (d-1))).mul
        ((he.mul continuous_const).mul ho)))).div ((hq.pow d).pow 2)
          (fun p => pow_ne_zero 2 (pow_ne_zero d (dilation_pos z p.2 p.1).ne'))
  have h := ShadowVerification.Parametric.hasDerivAt_integral_compact
    ((σ d).restrict (ray ⁻¹' A)) _ _ 0 hf hg (fun t x => dilation_diff z x t)
  have he : dilationDeriv z 0 = fun x => 2 - 2*(d:ℝ)*overlap z x := by
    funext x
    simp [dilationDeriv, dilationDenom]
    ring
  rw [he, integral_sub (integrable_const _)
    (((overlap_cont z).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _), integral_const_mul,
    integral_const, Measure.real, Measure.restrict_apply_univ, (ray_preserving d).measure_preimage
      ha.nullMeasurableSet, smul_eq_mul] at h
  convert h using 1
  unfold axisMoment Measure.real
  ring

end Xyeorexa
