import XyeorexaFormalization.Tilt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! The differential comparison on the open mass interval. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Xyeorexa

def width (n : ℕ) (a : ℝ) := ((n:ℝ)+1)*a*(1-root n a)
def slope (n : ℕ) (a : ℝ) := (1-root n a)^n*root n a/a

theorem width_pos (n : ℕ) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) : 0 < width n a :=
  mul_pos (mul_pos (by positivity) ha.1) (sub_pos.mpr (root_interior n ha).2)

theorem slope_pos (n : ℕ) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) : 0 < slope n a :=
  div_pos (mul_pos (pow_pos (sub_pos.mpr (root_interior n ha).2) _)
    (root_interior n ha).1) ha.1

theorem root_deriv (n : ℕ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (root n) (root n a / (((n:ℝ)+1)*a)) a := by
  unfold root
  convert Real.hasDerivAt_rpow_const (p := 1/((n:ℝ)+1)) (Or.inl ha.ne') using 1
  rw [Real.rpow_sub_one ha.ne']
  field_simp

theorem profile_deriv (n : ℕ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (profile n) (slope n a) a := by
  convert ((((root_deriv n ha).const_sub 1).pow (n+1)).const_sub 1) using 1
  · rfl
  simp only [slope, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp

theorem slope_deriv (n : ℕ) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (slope n) (-(n:ℝ)*slope n a / width n a) a := by
  have hp := ha.1
  have hu := sub_pos.mpr (root_interior n ha).2
  have he := root_deriv n hp
  convert (((((he.const_sub 1).pow n).mul he)).div (hasDerivAt_id' a) hp.ne') using 1
  · rfl
  cases n with
  | zero => simp [slope, width]; field_simp; ring
  | succ m =>
    simp only [slope, width, Nat.cast_succ, Nat.succ_sub_one, Pi.pow_apply, Pi.mul_apply, pow_succ]
    field_simp
    ring

theorem tilt_deriv (n : ℕ) (ε : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (tilt n ε) ((1-ε+2*ε*profile n a)*slope n a) a := by
  have h := profile_deriv n ha
  convert (h.const_mul (1-ε)).add ((h.pow 2).const_mul ε) using 1
  · rfl
  norm_num
  ring

theorem tilt_smooth (n : ℕ) (ε : ℝ) {a : ℝ} (ha : 0 < a) :
    ContDiffAt ℝ 2 (tilt n ε) a := by
  have hr : ContDiffAt ℝ 2 (root n) a := Real.contDiffAt_rpow_const_of_ne ha.ne'
  have hp : ContDiffAt ℝ 2 (profile n) a :=
    contDiffAt_const.sub ((contDiffAt_const.sub hr).pow (n+1))
  exact (contDiffAt_const.mul hp).add (contDiffAt_const.mul (hp.pow 2))

theorem tilt_deriv_pos (n : ℕ) {ε a : ℝ} (he : ε ∈ Ioo (0:ℝ) 1) (ha : a ∈ Ioo (0:ℝ) 1) :
    0 < deriv (tilt n ε) a := by
  rw [(tilt_deriv n ε ha.1).deriv]
  exact mul_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr he.2)
    (mul_nonneg (mul_nonneg (by norm_num) he.1.le)
      (profile_range n (Ioo_subset_Icc_self ha)).1)) (slope_pos n ha)

theorem tilt_second (n : ℕ) (ε : ℝ) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (tilt n ε))
      (2*ε*(slope n a)^2 - (n:ℝ)*deriv (tilt n ε) a / width n a) a := by
  have h := (((profile_deriv n ha.1).const_mul (2*ε)).const_add (1-ε)).mul (slope_deriv n ha)
  rw [(tilt_deriv n ε ha.1).deriv]
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
    exact (tilt_deriv n ε hx.1).deriv
  · ring

theorem tilt_strict (n : ℕ) {ε a : ℝ} (he : ε ∈ Ioo (0:ℝ) 1) (ha : a ∈ Ioo (0:ℝ) 1) :
    0 < deriv (deriv (tilt n ε)) a * width n a + n * deriv (tilt n ε) a := by
  rw [(tilt_second n ε ha).deriv, sub_mul, div_mul_cancel₀ _ (width_pos n ha).ne', sub_add_cancel]
  exact mul_pos (mul_pos (mul_pos (by norm_num) he.1) (sq_pos_of_pos (slope_pos n ha)))
    (width_pos n ha)

/-- The contracted Hessian cannot be nonnegative on an eigenvector with eigenvalue
-β once the sharp moment bound β ≤ 2 * width is available. -/
theorem curvature_contradiction (n : ℕ) {ε a β : ℝ} (he : ε ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : 0 < β) (hu : β ≤ 2 * width n a)
    (hq : 0 ≤ -deriv (deriv (tilt n ε)) a * β^2 - 2*n*deriv (tilt n ε) a*β) : False := by
  have hp := tilt_deriv_pos n he ha
  have hw := width_pos n ha
  have hn : 0 ≤ (n:ℝ)*deriv (tilt n ε) a := by positivity
  have h₁ := mul_pos (tilt_strict n he ha) hb
  have h₂ := mul_le_mul_of_nonneg_left hu hn
  have h₃ := mul_nonneg hq hw.le
  linarith only [mul_pos h₁ hb, mul_le_mul_of_nonneg_right h₂ hb.le, h₃]

end Xyeorexa
