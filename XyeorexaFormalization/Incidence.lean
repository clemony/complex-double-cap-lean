import XyeorexaFormalization.FrameLaw
/-! Genuine Haar frame incidence. -/
noncomputable section
open MeasureTheory Set Metric
namespace Xyeorexa

instance ν_prob (n : ℕ) : IsProbabilityMeasure (ν n) := by unfold ν; infer_instance

theorem pair_law (n : ℕ) :
    MeasurePreserving (pair n) (haar (n+2)) (ν n) :=
  ⟨(pair_continuous n).measurable, rfl⟩

theorem fst_law (n : ℕ) : MeasurePreserving Prod.fst (ν n) (μ (n+2)) := by
  refine ⟨measurable_fst, ?_⟩
  rw [ν, Measure.map_map measurable_fst (pair_continuous n).measurable]
  exact (column_law (0 : Fin (n+2))).map_eq

theorem snd_law (n : ℕ) : MeasurePreserving Prod.snd (ν n) (μ (n+2)) := by
  refine ⟨measurable_snd, ?_⟩
  rw [ν, Measure.map_map measurable_snd (pair_continuous n).measurable]
  exact (column_law (1 : Fin (n+2))).map_eq

theorem swap_law (n : ℕ) : MeasurePreserving Prod.swap (ν n) (ν n) := by
  obtain ⟨V, hv⟩ := frame_permute (Equiv.swap (0 : Fin (n+2)) 1)
  have hp : Prod.swap ∘ pair n = pair n ∘ (· * V) := by
    funext U
    simp [pair, column, act_mul, hv]
  refine ⟨measurable_swap, ?_⟩
  rw [ν, Measure.map_map measurable_swap (pair_continuous n).measurable, hp,
    ← Measure.map_map (pair_continuous n).measurable (continuous_mul_const V).measurable,
    right_invariance]

/-- A compact avoiding pair stays avoiding on taking images in the quotient.
No measurability of an arbitrary image is needed. -/
theorem no_incidence {n : ℕ} {A B : Set (UnitVec (n+2))}
    (hA : IsCompact A) (hB : IsCompact B)
    (h : ∀ x ∈ A, ∀ y ∈ B, inner ℂ x.val y.val ≠ 0) :
    ν n ((ray '' A) ×ˢ (ray '' B)) = 0 := by
  have hmeas := ((hA.image ray_continuous).prod (hB.image ray_continuous)).measurableSet
  rw [ν, Measure.map_apply (pair_continuous n).measurable hmeas]
  apply measure_mono_null (t := ∅) _ (measure_empty)
  rintro U ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩
  exact (h x hx y hy (ray_lifts_ortho ex ey (act_ortho U
    (show (0 : Fin (n+2)) ≠ 1 by exact zero_ne_one)))).elim

/-- The universal union bound uses only the marginals, no estimate on the operator. -/
theorem disjoint_marginals {X : Type*} [MeasurableSpace X]
    {m : Measure X} {p : Measure (X × X)} [IsProbabilityMeasure p]
    (h₁ : MeasurePreserving Prod.fst p m) (h₂ : MeasurePreserving Prod.snd p m)
    (A B : Set X) (hA : NullMeasurableSet A m) (hB : NullMeasurableSet B m)
    (hz : p (A ×ˢ B) = 0) : m.real A + m.real B ≤ 1 := by
  have hd : AEDisjoint p (Prod.fst ⁻¹' A) (Prod.snd ⁻¹' B) := hz
  have ht : NullMeasurableSet (Prod.snd ⁻¹' B) p := hB.preimage h₂.quasiMeasurePreserving
  rw [measureReal_def, measureReal_def, ← h₁.measure_preimage hA, ← h₂.measure_preimage hB]
  change p.real _ + p.real _ ≤ 1
  rw [← measureReal_union₀ ht hd]
  exact (measureReal_mono (subset_univ _)).trans_eq (by simp)

/-- The full two-set inequality in complex dimension 2. -/
theorem twoSet_two : TwoSet 0 := by
  intro A B hA hB hz
  simpa using disjoint_marginals (fst_law 0) (snd_law 0) A B hA hB hz

end Xyeorexa
