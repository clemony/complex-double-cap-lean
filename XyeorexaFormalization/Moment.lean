import XyeorexaFormalization.Caps
import XyeorexaFormalization.Curvature
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A sharp moment bound by integrating the upper tails
This uses only the indicated coordinate volume law. The tail integration, variational
comparison and coefficient are proved for all positive-dimensional complex projective spaces.
-/
noncomputable section
open Set MeasureTheory Filter
namespace Xyeorexa
variable {n : ℕ}

def CapDistribution (n : ℕ) : Prop :=
  ∀ r ∈ Icc (0:ℝ) 1, (σ (n+2)).real (cap (n+1) r) = r^(n+1)

def excess {d : ℕ} (z : UnitVec d) (r : ℝ) (x : UnitVec d) : ℝ :=
  max (overlap z x - (1-r)) 0

theorem excess_int {d : ℕ} [NeZero d] (z : UnitVec d) (r : ℝ) :
    Integrable (excess z r) (σ d) :=
  ((overlap_cont z).sub continuous_const |>.max continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_excess (hc : CapDistribution n) (z : UnitVec (n+2)) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) :
    ∫ x, excess z r x ∂σ (n+2) = r^(n+2) / ((n:ℝ)+2) := by
  let f := fun t : ℝ => (σ (n+2)).real {x | t < excess z r x}
  have hf : ∀ t ∉ Iic r, f t = 0 := by
    intro t ht
    have ht' : r < t := lt_of_not_ge ht
    have he : {x | t < excess z r x} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x
      have hu : overlap z x - (1-r) ≤ r := by linarith [overlap_le z x]
      exact not_lt_of_ge (le_trans (max_le hu hr.1) ht'.le)
    simp [f, he]
  rw [(excess_int z r).integral_eq_integral_meas_lt
    (Eventually.of_forall (fun x => le_max_right _ _))]
  change ∫ t in Ioi 0, f t = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict (Ioi 0)) hf,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  have hf' : EqOn f (fun t => (r-t)^(n+1)) (Ioc 0 r) := by
    intro t ht
    have he : {x | t < excess z r x} = {x | 1-(r-t) < overlap z x} := by
      ext x
      simp only [mem_ofPred_eq, excess, lt_max_iff, not_lt.mpr ht.1.le, or_false]
      constructor <;> intro <;> linarith
    unfold f
    rw [he, rotate_cap]
    exact hc _ ⟨sub_nonneg.mpr ht.2, (sub_le_self _ ht.1.le).trans hr.2⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hf', ← intervalIntegral.integral_of_le hr.1,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(n+1)) r,
    integral_pow, sub_self, sub_zero]
  simp only [zero_pow (show n+1+1 ≠ 0 by omega), sub_zero, Nat.cast_add, Nat.cast_one]
  ring

/-- The magnitude of the negative gradient along z, expressed as a signed moment. -/
def axisMoment {d : ℕ} (A : Set (Ray d)) (z : UnitVec d) : ℝ :=
  2 * (d:ℝ) * (∫ x in ray ⁻¹' A, overlap z x ∂σ d) - 2 * (μ d).real A

theorem moment_deficit (hc : CapDistribution n) (A : Set (Ray (n+2)))
    (hA : NullMeasurableSet A (μ (n+2))) (z : UnitVec (n+2)) :
    axisMoment A z + 2*((n:ℝ)+2) *
      (∫ x in (ray ⁻¹' A)ᶜ, excess z (root n ((μ (n+2)).real A)) x ∂σ (n+2)) ≤
      2 * width n ((μ (n+2)).real A) := by
  let a := (μ (n+2)).real A
  let r := root n a
  let S := ray ⁻¹' A
  have ha : a ∈ Icc 0 1 := prob_box _ _
  have hr : r ∈ Icc 0 1 := root_range _ ha
  have hs : (σ (n+2)).real S = a := (ray_preserving _).measureReal_preimage hA
  have hi : Integrable (overlap z) (σ (n+2)) :=
    (overlap_cont z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : (∫ x in S, overlap z x ∂σ (n+2)) ≤
      (∫ x in S, excess z r x ∂σ (n+2)) + a * (1-r) := by
    calc
      _ ≤ ∫ x in S, (excess z r x + (1-r)) ∂σ (n+2) := by
        apply setIntegral_mono hi.integrableOn ((excess_int z r).add (integrable_const _)).integrableOn
        intro x
        exact sub_le_iff_le_add.mp (le_max_left _ _)
      _ = (∫ x in S, excess z r x ∂σ (n+2)) + a * (1-r) := by
        rw [integral_add (excess_int z r).integrableOn (integrable_const _),
          setIntegral_const, hs, smul_eq_mul]
  have hS : NullMeasurableSet S (σ (n+2)) := hA.preimage (ray_preserving _).quasiMeasurePreserving
  have he := integral_add_compl₀ hS (excess_int z r)
  have hr' : r^(n+1) = a := root_pow n ha.1
  rw [integral_excess hc z hr, pow_succ r (n+1), hr'] at he
  have hi' := add_le_add_left hm (∫ x in Sᶜ, excess z r x ∂σ (n+2))
  rw [add_right_comm _ (a * _), he] at hi'
  unfold axisMoment
  push_cast
  have halg : 2*((n:ℝ)+2) * (a*r/((n:ℝ)+2)+a*(1-r)) - 2*a =
      2 * width n a := by
    change _ = 2 * (((n:ℝ)+1)*a*(1-r))
    field_simp
    ring
  change 2 * ((n:ℝ)+2) * (∫ x in S, overlap z x ∂σ (n+2)) - 2 * a +
    2*((n:ℝ)+2) * (∫ x in Sᶜ, excess z r x ∂σ (n+2)) ≤ 2 * width n a
  rw [← halg, sub_add_eq_add_sub, ← mul_add]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hi' (by positivity)) le_rfl

theorem moment_bound (hc : CapDistribution n) (A : Set (Ray (n+2)))
    (hA : NullMeasurableSet A (μ (n+2))) (z : UnitVec (n+2)) :
    axisMoment A z ≤ 2 * width n ((μ (n+2)).real A) := by
  refine le_trans (le_add_of_nonneg_right ?_) (moment_deficit hc A hA z)
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => le_max_right _ _)

theorem moment_rigidity (hc : CapDistribution n) (A : Set (Ray (n+2)))
    (hA : MeasurableSet A) (z : UnitVec (n+2))
    (he : 2 * width n ((μ (n+2)).real A) ≤ axisMoment A z) :
    A =ᵐ[μ (n+2)] rayCap z (root n ((μ (n+2)).real A)) := by
  let a := (μ (n+2)).real A
  let r := root n a
  let S := ray ⁻¹' A
  have hz : (∫ x in Sᶜ, excess z r x ∂σ (n+2)) = 0 := by
    apply le_antisymm _ (integral_nonneg fun _ => le_max_right _ _)
    have hm := (moment_deficit hc A hA.nullMeasurableSet z).trans he
    have hs : 2*((n:ℝ)+2) * (∫ x in Sᶜ, excess z r x ∂σ (n+2)) ≤ 0 :=
      (add_le_iff_nonpos_right _).mp hm
    exact nonpos_of_mul_nonpos_right hs (by positivity : 0 < 2*((n:ℝ)+2))
  have hnull := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall
    (fun _ => le_max_right _ _)) (excess_int z r).integrableOn).mp hz
  have hS : MeasurableSet S := hA.preimage ray_continuous.measurable
  have hsub : {x | 1-r < overlap z x} ≤ᵐ[σ (n+2)] S := by
    filter_upwards [(ae_restrict_iff' hS.compl).mp hnull] with x hx
    intro h
    by_contra hn
    have hv : 0 < excess z r x := lt_max_of_lt_left (sub_pos.mpr h)
    exact hv.ne' (hx hn)
  have hcap := (rayCap_open z r).measurableSet.nullMeasurableSet (μ := μ (n+2))
  symm
  refine ae_eq_of_ae_subset_of_measure_ge ?_ ?_ hcap (measure_ne_top _ _)
  · rw [ae_subset, ← (ray_preserving _).measure_preimage (hcap.diff hA.nullMeasurableSet),
      preimage_sdiff, preimage_rayCap]
    exact ae_subset.mp hsub
  · apply le_of_eq
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [rayCap_measure, hc r (root_range _ (prob_box _ _))]
    exact (root_pow n (show 0 ≤ a from measureReal_nonneg)).symm

end Xyeorexa
