import XyeorexaFormalization.Chart
import XyeorexaFormalization.MeanOrder
import XyeorexaFormalization.SamplePairing
/-! Conjugacy averaging for both members of a paired deformation. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Xyeorexa
variable {d : ℕ} [NeZero d]

theorem act_law (x : UnitVec d) :
    MeasurePreserving (fun U : Frame d => act U x) (haar d) (σ d) := by
  obtain ⟨V, rfl⟩ := frame_sends 0 x
  have hV : MeasurePreserving (· * V) (haar d) (haar d) :=
    ⟨(continuous_mul_const V).measurable, right_invariance V⟩
  exact (basis_orbit_law 0).comp hV

theorem massFn_one (A : Set (Ray d)) (ha : MeasurableSet A) :
    massFn A 1 = (μ d).real A := by
  have hm := (ray_preserving d).measureReal_preimage ha.nullMeasurableSet
  simp [massFn, hm]

theorem mass_mean (A : Set (Ray d)) (ha : MeasurableSet A)
    {T : EndC d} (ht : IsUnit T) :
    Integrable (fun U => massFn A (conjOp U T)) (haar d) ∧
    (∫ U, massFn A (conjOp U T) ∂haar d) = (μ d).real A := by
  let S := ray ⁻¹' A
  let w (x : UnitVec d) := ‖T x.val‖⁻¹ ^ (2*d)
  let D := ∫ x, w x ∂σ d
  have hc : Continuous w := by
    have hne (x : UnitVec d) : T x.val ≠ 0 := by
      rw [← asChange_apply ht]
      exact (asChange ht).injective.ne (unit_ne_zero x) |>.trans_eq (map_zero _)
    exact ((T.continuous.comp continuous_subtype_val).norm.inv₀
      (fun x => norm_ne_zero_iff.mpr (hne x))).pow _
  have he : D / D = 1 := by
    have h := massFn_apply (Set.univ : Set (Ray d)) MeasurableSet.univ (asChange ht)
    rw [asChange_map, show rayTurn (asChange ht) '' univ = univ from
      Set.image_univ_of_surjective (rayHomeo (asChange ht)).surjective, probReal_univ,
      massFn, preimage_univ, setIntegral_univ] at h
    exact h
  have hw (U : Frame d) (x : UnitVec d) :
      ‖conjOp U T x.val‖⁻¹ ^ (2*d) = w (act U x) := by
    change ‖(U⁻¹ : Frame d).val (T (U.val x.val))‖⁻¹ ^ (2*d) = _
    rw [Unitary.norm_map]
    rfl
  have hf (U : Frame d) :
      massFn A (conjOp U T) = (∫ x in S, w (act U x) ∂σ d) / D := by
    unfold massFn
    simp_rw [hw]
    rw [Draw.integral_push (σ_invariant U) w hc.measurable]
  have hi : Integrable (fun z : Frame d × UnitVec d => w (act z.1 z.2))
      ((haar d).prod ((σ d).restrict S)) :=
    (hc.comp act_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hf]
  refine ⟨hi.integral_prod_left.div_const _, ?_⟩
  rw [integral_div, integral_integral_swap (f := fun U x => w (act U x)) hi]
  have ho (x : UnitVec d) : (∫ U, w (act U x) ∂haar d) = D :=
    Draw.integral_push (act_law x) w hc.measurable
  simp_rw [ho]
  rw [setIntegral_const, smul_eq_mul, mul_div_assoc, he, mul_one]
  exact (ray_preserving d).measureReal_preimage ha.nullMeasurableSet

def delta (A : Set (Ray d)) (X : EndC d) := massFn A (1+X) - (μ d).real A

def linearGain (A B : Set (Ray d)) (c : ℝ) (X : EndC d) :=
  c * delta A X + (massFn B (dualOp (1+X)) - (μ d).real B)

theorem linearGain_mean (A B : Set (Ray d)) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (c : ℝ) :
    ∀ᶠ X : EndC d in 𝓝 0, Integrable (fun U => linearGain A B c (conjOp U X)) (haar d) ∧
      (∫ U, linearGain A B c (conjOp U X) ∂haar d) = 0 := by
  filter_upwards [near_unit d] with X hX
  obtain ⟨ha₁,ha₂⟩ := mass_mean A ha hX
  obtain ⟨hb₁,hb₂⟩ := mass_mean B hb (dual_unit hX)
  simp only [linearGain, delta, ← conj_add, dual_conj _ hX]
  have hi := (ha₁.sub (integrable_const ((μ d).real A))).const_mul c
  have hj := hb₁.sub (integrable_const ((μ d).real B))
  refine ⟨hi.add hj, ?_⟩
  refine (integral_add hi hj).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_const_mul, integral_sub ha₁ (integrable_const _),
    integral_sub hb₁ (integrable_const _), ha₂, hb₂]
  simp

end Xyeorexa
