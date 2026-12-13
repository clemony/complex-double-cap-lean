import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import XyeorexaFormalization.Upstream.RadialChange
import XyeorexaFormalization.Caps

/-! Single-ray change of measure and transport of null sets. -/
noncomputable section
open MeasureTheory Set
open ShadowVerification.Spherical ShadowVerification.Radial
namespace Xyeorexa
variable {d : ℕ}

abbrev Change (d : ℕ) := Vec d ≃L[ℂ] Vec d

def turn (T : Change d) := actionHomeomorph (T.restrictScalars ℝ)

theorem turn_val (T : Change d) (x : UnitVec d) :
    (turn T x).val = ‖T x.val‖⁻¹ • T x.val := rfl

theorem turn_inv (T : Change d) (x : UnitVec d) : turn T.symm (turn T x) = x :=
  (turn T).symm_apply_apply x

theorem turn_phase (T : Change d) {x y : UnitVec d} (h : ray x = ray y) :
    ray (turn T x) = ray (turn T y) := by
  obtain ⟨c,hc,hxy⟩ := (ray_eq_iff _ _).mp h
  apply (ray_eq_iff _ _).mpr
  refine ⟨c,hc,?_⟩
  rw [turn_val, turn_val, hxy, map_smul, norm_smul, hc, one_mul, smul_comm]

def rayTurn (T : Change d) (z : Ray d) := ray (turn T (ray_surjective z).choose)

@[simp] theorem rayTurn_apply (T : Change d) (x : UnitVec d) :
    rayTurn T (ray x) = ray (turn T x) :=
  turn_phase T (ray_surjective _).choose_spec

theorem rayTurn_cont (T : Change d) : Continuous (rayTurn T) := by
  rw [quotient_ray.continuous_iff, show rayTurn T ∘ ray = ray ∘ turn T from
    funext (rayTurn_apply T)]
  exact ray_continuous.comp (turn T).continuous

theorem rayTurn_inv (T : Change d) (z : Ray d) : rayTurn T.symm (rayTurn T z) = z := by
  obtain ⟨x,rfl⟩ := ray_surjective z
  rw [rayTurn_apply, rayTurn_apply, turn_inv]

def rayHomeo (T : Change d) : Ray d ≃ₜ Ray d where
  toFun := rayTurn T
  invFun := rayTurn T.symm
  left_inv := rayTurn_inv T
  right_inv := rayTurn_inv T.symm
  continuous_toFun := rayTurn_cont T
  continuous_invFun := rayTurn_cont T.symm

theorem rayTurn_meas (T : Change d) {A : Set (Ray d)} (ha : MeasurableSet A) :
    MeasurableSet (rayTurn T '' A) :=
  (rayHomeo T).measurableEmbedding.measurableSet_image.mpr ha

theorem rayTurn_mem (T : Change d) {A : Set (Ray d)} (x : UnitVec d) :
    ray (turn T x) ∈ rayTurn T '' A ↔ ray x ∈ A := by
  rw [← rayTurn_apply]
  exact (rayHomeo T).injective.mem_set_image

theorem lift_turn (T : Change d) (A : Set (Ray d)) :
    ray ⁻¹' (rayTurn T '' A) = turn T '' (ray ⁻¹' A) := by
  ext x
  obtain ⟨x,rfl⟩ := (turn T).surjective x
  rw [mem_preimage, rayTurn_mem, (turn T).injective.mem_set_image]
  rfl

variable [NeZero d]

theorem turn_quasi (T : Change d) : QuasiMeasurePreserving (turn T) (σ d) (σ d) := by
  refine ⟨(turn T).measurable.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro A ha hz
  rw [Measure.map_apply (turn T).measurable ha, ← (turn T).image_symm]
  change probability volume (action (T.symm.restrictScalars ℝ) '' A) = 0
  change probability volume A = 0 at hz
  rw [probability_image _ _ _ ha, Measure.restrict_eq_zero.mpr hz]
  simp

/-- Haar mass of a projective image. The determinant is complex, squared in modulus. -/
theorem ray_jacobian (T : Change d) (A : Set (Ray d)) (ha : MeasurableSet A) :
    (μ d).real (rayTurn T '' A) = ‖LinearMap.det (T : Vec d →ₗ[ℂ] Vec d)‖^2 *
      ∫ x in ray ⁻¹' A, ‖T x.val‖⁻¹ ^ (2*d) ∂σ d := by
  rw [← (ray_preserving d).measureReal_preimage (rayTurn_meas T ha).nullMeasurableSet,
    lift_turn]
  have hdim : Module.finrank ℝ (Vec d) = 2*d := by
    rw [← Module.finrank_mul_finrank ℝ ℂ]
    simp [Vec, Complex.finrank_real_complex]
  have hdet : |LinearMap.det (T.restrictScalars ℝ : Vec d →ₗ[ℝ] Vec d)| =
      ‖LinearMap.det (T : Vec d →ₗ[ℂ] Vec d)‖^2 := by
    change |LinearMap.det ((T : Vec d →ₗ[ℂ] Vec d).restrictScalars ℝ)| = _
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
    simp [Complex.normSq_eq_norm_sq]
  have he := transformedArea_integral volume (T.restrictScalars ℝ) (ray ⁻¹' A)
    (ray_continuous.measurable ha)
  rw [hdim,hdet] at he
  exact he

end Xyeorexa
