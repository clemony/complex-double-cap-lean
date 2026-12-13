import XyeorexaFormalization.Statement
import Mathlib.Tactic
/-! The projector quotient, literal avoidance and compact approximation. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Xyeorexa
variable {d : ℕ}

@[simp] theorem unit_norm (x : UnitVec d) : ‖x.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

theorem unit_ne_zero (x : UnitVec d) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

theorem ray_continuous : Continuous (@ray d) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul
    ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).star

theorem ray_surjective : Function.Surjective (@ray d) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

/-- The fibers are precisely full phase circles, including every unit representative. -/
theorem ray_eq_iff (x y : UnitVec d) :
    ray x = ray y ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ x.val = c • y.val := by
  constructor
  · intro h
    have hx : ∃ i, x.val i ≠ 0 := by
      by_contra! hx
      exact unit_ne_zero x (by ext i; exact hx i)
    obtain ⟨i, hi⟩ := hx
    let c := star (y.val i) / star (x.val i)
    have hc : x.val = c • y.val := by
      ext j
      have he := congrFun (congrFun (congrArg Subtype.val h) j) i
      change x.val j * star (x.val i) = y.val j * star (y.val i) at he
      change x.val j = star (y.val i) / star (x.val i) * y.val j
      rw [div_mul_eq_mul_div, eq_div_iff (star_ne_zero.mpr hi), mul_comm (star _)]
      exact he
    exact ⟨c, by simpa [norm_smul] using (congrArg norm hc).symm, hc⟩
  · rintro ⟨c, hc, h⟩
    apply Subtype.ext
    funext i j
    have hcc : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
      norm_num
    change x.val i * star (x.val j) = y.val i * star (y.val j)
    rw [h, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, star_mul]
    calc
      _ = c * star c * (y.val i * star (y.val j)) := by ring
      _ = _ := by rw [hcc, one_mul]

theorem ray_lifts_ortho {x y u v : UnitVec d} (hx : ray x = ray u)
    (hy : ray y = ray v) (h : inner ℂ u.val v.val = 0) : inner ℂ x.val y.val = 0 := by
  obtain ⟨c, _, hc⟩ := (ray_eq_iff _ _).mp hx
  obtain ⟨b, _, hb⟩ := (ray_eq_iff _ _).mp hy
  rw [hc, hb, inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]

instance σ_prob (d : ℕ) [NeZero d] : IsProbabilityMeasure (σ d) := by
  let : NeZero (volume : Measure (Vec d)).toSphere :=
    ⟨Measure.toSphere_ne_zero volume⟩
  unfold σ
  infer_instance

theorem ray_preserving (d : ℕ) :
    MeasurePreserving (@ray d) (σ d) (μ d) := ⟨ray_continuous.measurable, rfl⟩

instance μ_prob (d : ℕ) [NeZero d] : IsProbabilityMeasure (μ d) :=
  by unfold μ; infer_instance

/-- For a completed-measurable set a Borel core can be approximated from inside. -/
theorem compact_test {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {m : Measure X}
    [IsFiniteMeasure m] [m.InnerRegularCompactLTTop] {A : Set X}
    (hA : NullMeasurableSet A m) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ K ⊆ A, IsCompact K → m.real K ≤ b) : m.real A ≤ b := by
  by_contra! hlt
  obtain ⟨B, hBA, hB, he⟩ := hA.exists_measurable_subset_ae_eq
  have hlt' : ENNReal.ofReal b < m B := by
    rw [measure_congr he]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hb (measure_ne_top _ _)).2 hlt
  obtain ⟨K, hKB, hK, hm⟩ := hB.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hlt'
  exact (not_lt_of_ge (h K (hKB.trans hBA) hK))
    ((ENNReal.ofReal_lt_iff_lt_toReal hb (measure_ne_top _ _)).1 hm)

end Xyeorexa
