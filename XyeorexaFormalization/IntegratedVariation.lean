import XyeorexaFormalization.ObjectiveForm
import XyeorexaFormalization.Upstream.IntegratedDensity
import XyeorexaFormalization.Stationary

/-! Actual derivatives of the volume integral and the full paired objective test. -/
noncomputable section
open Matrix MeasureTheory Filter ShadowVerification.Projective
open scoped Matrix.Norms.Elementwise ComplexOrder Topology
namespace Xyeorexa.HermitianAlgebra

variable {d n : ℕ}

def volumeLine (A : Set (Ray d)) (H : CMat d) : ℝ → ℝ :=
  densityIntegral (σ d) (ray ⁻¹' A) ((2*d : ℕ) : ℝ)
    (H.toEuclideanLin.toContinuousLinearMap.restrictScalars ℝ)

theorem volumeLine_zero [NeZero d] (A : Set (Ray d)) (ha : MeasurableSet A) (H : CMat d) :
    volumeLine A H 0 = (μ d).real A := by
  rw [← (ray_preserving d).measureReal_preimage ha.nullMeasurableSet]
  unfold volumeLine densityIntegral
  simp_rw [flowDensity_zero _ _ _ (unit_norm _)]
  simp

theorem vec_inner (x y : Vec d) :
    inner ℝ x y = (inner ℂ x y).re := by
  simp only [PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

set_option maxHeartbeats 500000 in
theorem volumeLine_derivs [NeZero d] (A : Set (Ray d)) (H : CMat d) (h : H.IsHermitian) :
    TwoDerivs (volumeLine A H) (firstMass A H) (secondMass A H) := by
  let L := H.toEuclideanLin.toContinuousLinearMap.restrictScalars ℝ
  let N := ((2*d : ℕ) : ℝ)
  let S := ray ⁻¹' A
  have hd : ∀ t, HasDerivAt (volumeLine A H) (∫ x in S, densityD N L x.val t ∂σ d) t :=
    densityIntegral_hasDeriv (σ d) S N L
  have he : deriv (volumeLine A H) = fun t => ∫ x in S, densityD N L x.val t ∂σ d :=
    funext fun t => (hd t).deriv
  have h1 (x : UnitVec d) : inner ℝ x.val (L x.val) = axisValue H x := by
    exact vec_inner x.val (L x.val)
  have h2 (x : UnitVec d) : inner ℝ x.val (L (L x.val)) = axisValue (H^2) x := by
    rw [axisValue, pow_two, Matrix.toLpLin_mul 2 2 2]
    exact vec_inner x.val (L (L x.val))
  have hs : ∀ u v : Vec d, inner ℝ (L u) v = inner ℝ u (L v) := by
    intro u v
    rw [vec_inner, vec_inner]
    exact congrArg Complex.re ((Matrix.isSymmetric_toEuclideanLin_iff.mpr h) u v)
  refine ⟨Eventually.of_forall fun t => (hd t).differentiableAt, ?_, ?_⟩
  · have h0 : firstMass A H = ∫ x in S, -N * inner ℝ x.val (L x.val) ∂σ d := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change dOne H x = -N * inner ℝ x.val (L x.val)
      rw [h1, dOne]
      simp only [N, Nat.cast_mul, Nat.cast_ofNat]
    rw [h0]
    exact densityIntegral_hasDeriv_zero (σ d) S N L
  · have h0 : secondMass A H = ∫ x in S, densityDD N L x.val 0 ∂σ d := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change dTwo H x = densityDD N L x.val 0
      rw [densityDD_zero N L x hs, h2, h1, dTwo]
      simp only [N, Nat.cast_mul, Nat.cast_ofNat]
    rw [he, h0]
    exact densityIntegralD_hasDeriv (σ d) S N L 0

theorem necessary_psd {h : ℝ → ℝ} {A B : Set (Ray (n+2))}
    (hc : Contact n h A B)
    (hm : ∀ c : GenIndex (n+2) → ℝ, ∀ t,
      volumeLine B (direction c) (-t) + h (volumeLine A (direction c) t) ≤
        (μ (n+2)).real B + h ((μ (n+2)).real A)) :
    (negHessian A B (deriv h ((μ (n+2)).real A))
      (deriv (deriv h) ((μ (n+2)).real A))).PosSemidef := by
  apply negHessian_psd
  intro c
  exact test_at_maximum (volumeLine_derivs A _ (direction_hermitian c))
    (volumeLine_derivs B _ (direction_hermitian c))
    (volumeLine_zero A hc.maximum.1 _) (volumeLine_zero B hc.maximum.2.1 _) hc.smooth (hm c)

end Xyeorexa.HermitianAlgebra
