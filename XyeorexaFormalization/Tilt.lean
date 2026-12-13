import XyeorexaFormalization.Optimizer

/-!
# A polynomial tilt of the sharp profile

For d = n+2 the root exponent is 1/(n+1). Instead of an integral tilt,
compose the sharp profile with t ↦ t - ε t (1-t). The extra second
derivative term is strictly positive at every interior point.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Xyeorexa

def root (n : ℕ) (a : ℝ) := a ^ (1 / ((n:ℝ)+1))
def profile (n : ℕ) (a : ℝ) := 1 - (1 - root n a) ^ (n+1)
def tilt (n : ℕ) (ε a : ℝ) :=
  (1-ε) * profile n a + ε * (profile n a) ^ 2

theorem root_pow (n : ℕ) {a : ℝ} (ha : 0 ≤ a) : root n a ^ (n+1) = a := by
  rw [root, one_div, ← Nat.cast_add_one, Real.rpow_inv_natCast_pow ha (Nat.succ_ne_zero _)]

theorem root_range (n : ℕ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : root n a ∈ Icc (0:ℝ) 1 :=
  ⟨Real.rpow_nonneg ha.1 _, Real.rpow_le_one ha.1 ha.2 (by positivity)⟩

theorem root_interior (n : ℕ) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    root n a ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos ha.1 _, Real.rpow_lt_one ha.1.le ha.2 (by positivity)⟩

theorem profile_range (n : ℕ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    profile n a ∈ Icc (0 : ℝ) 1 := by
  have hr := root_range n ha
  have hu : 0 ≤ 1 - root n a := sub_nonneg.mpr hr.2
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hu (sub_le_self _ hr.1)), sub_le_self _ (pow_nonneg hu _)⟩

theorem profile_iff (n : ℕ) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b) :
    root n a + root n b ≤ 1 ↔ b + profile n a ≤ 1 := by
  have h := (pow_le_pow_iff_left₀ (Real.rpow_nonneg hb (1/((n:ℝ)+1)))
    (sub_nonneg.mpr (root_range n ha).2) (Nat.succ_ne_zero n))
  change root n b ^ (n+1) ≤ (1 - root n a) ^ (n+1) ↔ root n b ≤ _ at h
  rw [root_pow n hb] at h
  unfold profile
  rw [add_comm, ← le_sub_iff_add_le, ← h]
  constructor <;> intro <;> linarith

theorem profile_mono (n : ℕ) : MonotoneOn (profile n) (Icc 0 1) := by
  intro a ha b hb hab
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr (root_range n hb).2)
    (sub_le_sub_left (Real.rpow_le_rpow ha.1 hab (by positivity : 0 ≤ 1/((n:ℝ)+1))) _) _) _

theorem tilt_mono (n : ℕ) {ε : ℝ} (he : ε ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (tilt n ε) (Icc 0 1) := by
  intro a ha b hb hab
  have h := profile_mono n ha hb hab
  exact add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr he.2.le))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (profile_range n ha).1 h _) he.1.le)

theorem tilt_cont (n : ℕ) (ε : ℝ) : Continuous (tilt n ε) := by
  have hr : Continuous (root n) :=
    continuous_id.rpow_const (fun _ => Or.inr (by positivity))
  unfold tilt profile
  fun_prop

@[simp] theorem tilt_zero (n : ℕ) (ε : ℝ) : tilt n ε 0 = 0 := by
  simp [tilt, profile, root, Real.zero_rpow (by positivity : ((n:ℝ)+1)⁻¹ ≠ 0)]

@[simp] theorem tilt_one (n : ℕ) (ε : ℝ) : tilt n ε 1 = 1 := by
  simp [tilt, profile, root]

/-- An explicit small tilt still detects every strict violation. -/
theorem tilt_detects (n : ℕ) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hv : 1 < b + profile n a) :
    ∃ ε ∈ Ioo (0:ℝ) 1, 1 < b + tilt n ε a := by
  have hp := profile_range n ha
  let ε := (b + profile n a - 1) / 2
  have he : 0 < ε := by unfold ε; linarith
  refine ⟨ε, ⟨he, by unfold ε; linarith [hp.2,hb.2]⟩, ?_⟩
  have hm := mul_le_mul_of_nonneg_left hp.2 he.le
  have hh := mul_nonneg he.le (sq_nonneg (profile n a))
  have hg : b + profile n a = 1 + 2 * ε := by unfold ε; ring
  unfold tilt
  linarith

theorem maximum_of_violation (n : ℕ) (hc : IsCompactOperator (funk n)) (hfail : ¬ TwoSet n) :
    ∃ ε ∈ Ioo (0:ℝ) 1, ∃ A B, Maximum n (tilt n ε) A B ∧
      (μ (n+2)).real A ∈ Ioo (0:ℝ) 1 ∧ (μ (n+2)).real B ∈ Ioo (0:ℝ) 1 ∧
      1 < (μ (n+2)).real B + tilt n ε ((μ (n+2)).real A) := by
  unfold TwoSet at hfail
  push Not at hfail
  obtain ⟨A,B,hA,hB,hz,hv⟩ := hfail
  have h₁ := prob_box (μ (n+2)) A
  have h₂ := prob_box (μ (n+2)) B
  obtain ⟨ε,he,hε⟩ := tilt_detects n h₁ h₂
    (lt_of_not_ge (fun h => hv.not_ge ((profile_iff n h₁ h₂.1).mpr h)))
  obtain ⟨C,D,hm⟩ := maximum_of_compact n _ hc (tilt_cont n ε).continuousOn (tilt_mono n he)
  have hgt := hε.trans_le (hm.2.2.2 A B hA hB hz)
  have hi := interior_of_violation (tilt_zero _ _) (tilt_one _ _) (tilt_mono n he) hm hgt
  exact ⟨ε,he,C,D,hm,hi.1,hi.2,hgt⟩

end Xyeorexa
