import XyeorexaFormalization.MovingVolumes
import XyeorexaFormalization.GradientAxis
import XyeorexaFormalization.Tangent

/-! The skew and scalar directions preserve volume. The other directions detect the gradient. -/
noncomputable section
open MeasureTheory Set Filter NormedSpace
open scoped Topology Matrix.Norms.Elementwise
namespace Xyeorexa.HermitianAlgebra
open Orders
variable {d : ℕ} {A : Set (Ray d)} {X : EndC d}

theorem massFn_scale (A : Set (Ray d)) (T : EndC d) {s : ℝ} (hs : s ≠ 0) :
    massFn A (s • T) = massFn A T := by
  have he (v : Vec d) : ‖(s • T) v‖⁻¹ ^ (2*d) =
      ‖s‖⁻¹ ^ (2*d) * ‖T v‖⁻¹ ^ (2*d) := by
    change ‖s • T v‖⁻¹ ^ (2*d) = _
    rw [norm_smul, mul_inv, mul_pow]
  unfold massFn
  simp_rw [he, integral_const_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hs)))

theorem massFn_unitary (A : Set (Ray d)) (T : EndC d) (U : Frame d) :
    massFn A (U.val * T) = massFn A T := by
  have he (v : Vec d) : ‖(U.val * T) v‖ = ‖T v‖ := Unitary.norm_map U (T v)
  unfold massFn
  simp_rw [he]

theorem along_skew (hf : AnalyticAt ℝ (delta A) X) (K : EndC d) (hk : IsSkewAdjoint K) :
    along (delta A) K X = 0 := by
  have he : delta A ∘ orbit K X = fun _ => delta A X := by
    funext t
    rw [Function.comp_apply, delta, orbit, add_comm (1 : EndC d), sub_add_cancel]
    exact congrArg (· - (μ d).real A)
      (massFn_unitary A (1+X) ⟨_,exp_smul_skewAdjoint_unitary K hk t⟩)
  rw [← orbit_first hf, he, deriv_const]

theorem along_scalar (hf : AnalyticAt ℝ (delta A) X) (c : ℝ) :
    along (delta A) (c • 1) X = 0 := by
  have he : delta A ∘ orbit (c • 1) X = fun _ => delta A X := by
    funext t
    rw [Function.comp_apply, delta, orbit, add_comm (1 : EndC d), sub_add_cancel,
      smul_smul, ← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm,
      ← Algebra.smul_def, ← Real.exp_eq_exp_ℝ, massFn_scale _ _ (Real.exp_pos _).ne']
    rfl
  rw [← orbit_first hf, he, deriv_const]

theorem along_add (f : EndC d → ℝ) (V W X : EndC d) :
    along f (V+W) X = along f V X + along f W X := by
  simp only [along, add_mul, map_add]

variable [NeZero d]

theorem grad_zero (ha : MeasurableSet A) (h : ∀ z, axisMoment A z = 0) : grad A = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [map_zero]
  ext1 v
  by_cases hv : v = 0
  · simp [hv]
  let z : UnitVec d := ⟨normalize v, mem_sphere_zero_iff_norm.mpr (norm_normalize hv)⟩
  have he := grad_axis A ha z (fun w => by rw [h w,h z])
  rw [h, neg_zero, Complex.ofReal_zero, zero_smul] at he
  have hlin := ((grad A).toEuclideanLin.restrictScalars ℝ).map_smul ‖v‖ z.val
  change (grad A).toEuclideanLin (‖v‖ • normalize v) = ‖v‖ • (grad A).toEuclideanLin z.val at hlin
  rw [norm_smul_normalize, he, smul_zero] at hlin
  exact hlin

theorem first_zero (ha : MeasurableSet A) (h : ∀ z, axisMoment A z = 0)
    (u : GenIndex d → ℝ) : firstMass A (direction u) = 0 := by
  have he := (firstCoord_eval A u).symm
  change (firstMass A (direction u) : ℂ) = _ at he
  apply Complex.ofReal_injective
  rw [he]
  simp [firstCoord, grad_zero ha h, tr]

end Xyeorexa.HermitianAlgebra
