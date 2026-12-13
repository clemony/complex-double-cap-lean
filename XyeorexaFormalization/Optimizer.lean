import XyeorexaFormalization.Incidence
import XyeorexaFormalization.Upstream.CouplingOperator
import XyeorexaFormalization.Upstream.CompactSelfAdjointSquare

/-!
# The direct method on the actual incidence measure
The weak-limit approach is informed by LeanShadow's ProfileClosedness (Apache-2.0).
Here the region is downward closed, so no trimming or pointwise shadow is required.
-/
noncomputable section
open MeasureTheory Set Filter ShadowVerification
open scoped Topology ENNReal
namespace Xyeorexa

def funk (n : ℕ) := CouplingOperator.operator (μ (n+2)) (ν n) (fst_law n) (snd_law n)

theorem funk_pairing (n : ℕ) (u v : Lp ℝ 2 (μ (n+2))) :
    inner ℝ u (funk n v) = ∫ z, u z.1 * v z.2 ∂ν n :=
  CouplingOperator.pairing _ _ _ _ u v

theorem funk_symmetric (n : ℕ) : (funk n).toLinearMap.IsSymmetric :=
  CouplingOperator.symmetric _ _ _ _ (swap_law n)

theorem funk_contracts (n : ℕ) (u : Lp ℝ 2 (μ (n+2))) :
    ‖funk n u‖ ≤ ‖u‖ := CouplingOperator.norm_apply_le _ _ _ _ u

theorem funk_compact_of_square (n : ℕ) (hc : IsCompactOperator ((funk n).comp (funk n))) :
    IsCompactOperator (funk n) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact CompactSquare.compact_of_comp_self (funk n) (funk_symmetric n) hc

section Abstract
open WeakIndicators
variable {X : Type} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
  (p : Measure (X × X))
  (hf : MeasurePreserving Prod.fst p m) (hs : MeasurePreserving Prod.snd p m)

/-- Prescribed lower bounds on the two masses. -/
def region : Set (ℝ × ℝ) :=
  {q | ∃ A B : Set X, MeasurableSet A ∧ MeasurableSet B ∧ p (A ×ˢ B) = 0 ∧
      (0,0) ≤ q ∧ q.1 ≤ m.real A ∧ q.2 ≤ m.real B}

theorem prob_box (A : Set X) : m.real A ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (subset_univ A)).trans_eq (by simp)⟩

theorem region_bounds {z : ℝ × ℝ} (hz : z ∈ region m p) : z ∈ Icc (0,0) (1,1) := by
  obtain ⟨A,B,_,_,_,hl,ha,hb⟩ := hz
  exact ⟨hl, ha.trans (prob_box m A).2, hb.trans (prob_box m B).2⟩

theorem weak_mass_ge (A : ℕ → Set X) (hA : ∀ j, MeasurableSet (A j))
    (u : Lp ℝ 2 m) (hu : HilbertWeak.Converges (fun j => indicator m (A j) (hA j)) u)
    {a : ℕ → ℝ} {b : ℝ} (ht : Tendsto a atTop (𝓝 b)) (ha : ∀ j, a j ≤ m.real (A j)) :
    b ≤ m.real {x | 0 < u x} := by
  have h := setIntegral_tendsto m A hA u hu univ MeasurableSet.univ
  simp only [inter_univ, setIntegral_univ] at h
  exact (le_of_tendsto_of_tendsto ht h (Eventually.of_forall ha)).trans
    (integral_le_positiveSupport m u (nonneg_ae m A hA u hu) (le_one_ae m A hA u hu))

set_option maxHeartbeats 900000 in
theorem compact_region [IsSeparable m]
    (hc : IsCompactOperator (CouplingOperator.operator m p hf hs)) :
    IsCompact (region m p) := by
  refine isCompact_Icc.of_isClosed_subset ?_ (fun _ h => region_bounds m p h)
  apply IsSeqClosed.isClosed
  intro z w hz hw
  choose A B hA hB hz' hl ha hb using hz
  obtain ⟨u,v,s,hm,hu,hv⟩ := exists_pair_weak_limits m A B hA hB
  have h0 : (0,0) ≤ w := ge_of_tendsto hw (Eventually.of_forall hl)
  have hac := fun j => hA (s j)
  have hbc := fun j => hB (s j)
  have hzero : (∫ x, u x.1 * v x.2 ∂p) = 0 := by
    rw [← CouplingOperator.pairing m p hf hs]
    refine HilbertWeak.inner_image_eq_zero _ hc (fun j => indicator m (A (s j)) (hac j))
      (fun j => indicator m (B (s j)) (hbc j)) u v hu hv 1 1
      (fun j => indicator_norm_le_one m _ _) (fun j => indicator_norm_le_one m _ _) ?_
    intro j
    rw [CouplingOperator.pairing, IncidenceRounding.indicator_product_integral m p hf hs,
      measureReal_def, hz', ENNReal.toReal_zero]
  have ha0 := nonneg_ae m (A ∘ s) hac u hu
  have hb0 := nonneg_ae m (B ∘ s) hbc v hv
  exact ⟨_, _, positiveSupport_measurable m u, positiveSupport_measurable m v,
    IncidenceRounding.positiveSupports_incidence_zero m p hf hs u v ha0 hb0 hzero, h0,
    weak_mass_ge m (A ∘ s) hac u hu (hw.fst_nhds.comp hm.tendsto_atTop) (fun j => ha (s j)),
    weak_mass_ge m (B ∘ s) hbc v hv (hw.snd_nhds.comp hm.tendsto_atTop) (fun j => hb (s j))⟩

omit [IsProbabilityMeasure m] in
/-- A completed-measurable pair supplies the same point of the Borel region. -/
theorem in_region {A B : Set X} (hA : NullMeasurableSet A m) (hB : NullMeasurableSet B m)
    (hz : p (A ×ˢ B) = 0) : (m.real A, m.real B) ∈ region m p := by
  obtain ⟨C, hC, hcm, hca⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨D, hD, hdm, hdb⟩ := hB.exists_measurable_subset_ae_eq
  exact ⟨C, D, hcm, hdm, measure_mono_null (prod_mono hC hD) hz,
    ⟨measureReal_nonneg, measureReal_nonneg⟩,
    (measureReal_congr hca).symm.le, (measureReal_congr hdb).symm.le⟩

end Abstract

/-- The precise extremality property used at a point of contact. -/
def Maximum (n : ℕ) (h : ℝ → ℝ) (A B : Set (Ray (n+2))) : Prop :=
  MeasurableSet A ∧ MeasurableSet B ∧ ν n (A ×ˢ B) = 0 ∧
  ∀ C D : Set (Ray (n+2)), NullMeasurableSet C (μ (n+2)) →
    NullMeasurableSet D (μ (n+2)) → ν n (C ×ˢ D) = 0 →
    (μ (n+2)).real D + h ((μ (n+2)).real C) ≤
      (μ (n+2)).real B + h ((μ (n+2)).real A)

theorem maximum_of_compact (n : ℕ) (h : ℝ → ℝ)
    (hc : IsCompactOperator (funk n)) (hcont : ContinuousOn h (Icc 0 1))
    (hmon : MonotoneOn h (Icc 0 1)) :
    ∃ A B, Maximum n h A B := by
  let m := μ (n+2)
  let p := ν n
  have hr := compact_region m p (fst_law n) (snd_law n) hc
  have hne : (region m p).Nonempty :=
    ⟨(0,0), ∅, ∅, MeasurableSet.empty, MeasurableSet.empty, by simp,
      le_rfl, measureReal_nonneg, measureReal_nonneg⟩
  let obj := fun z : ℝ × ℝ => z.2 + h z.1
  have hobj : ContinuousOn obj (region m p) :=
    continuous_snd.continuousOn.add (hcont.comp continuous_fst.continuousOn
      (fun _ hz => ⟨(region_bounds m p hz).1.1, (region_bounds m p hz).2.1⟩))
  obtain ⟨z,hz,hmax⟩ := hr.exists_isMaxOn hne hobj
  have hbox := region_bounds m p hz
  obtain ⟨A,B,ha,hb,hab,_,hma,hmb⟩ := hz
  refine ⟨A,B,ha,hb,hab,?_⟩
  intro C D hC hD hcd
  have hle : obj (m.real C, m.real D) ≤ obj z := hmax (in_region m p hC hD hcd)
  exact hle.trans (add_le_add hmb
    (hmon ⟨hbox.1.1,hbox.2.1⟩ (prob_box m A) hma))

theorem interior_of_violation {n : ℕ} {h : ℝ → ℝ}
    (h0 : h 0 = 0) (h1 : h 1 = 1) (hmon : MonotoneOn h (Icc 0 1))
    {A B : Set (Ray (n+2))} (hmax : Maximum n h A B)
    (hv : 1 < (μ (n+2)).real B + h ((μ (n+2)).real A)) :
    (μ (n+2)).real A ∈ Ioo (0 : ℝ) 1 ∧ (μ (n+2)).real B ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨ha,hb,hz,_⟩ := hmax
  have hs := disjoint_marginals (fst_law n) (snd_law n) A B
    ha.nullMeasurableSet hb.nullMeasurableSet hz
  have hma := prob_box (μ (n+2)) A
  have hmb := prob_box (μ (n+2)) B
  have he := hmon hma (right_mem_Icc.mpr zero_le_one) hma.2
  have hpa : 0 < (μ (n+2)).real A := by
    by_contra! hle
    rw [le_antisymm hle hma.1, h0, add_zero] at hv
    exact hv.not_ge hmb.2
  refine ⟨⟨hpa, ?_⟩, ?_, ?_⟩ <;> linarith

end Xyeorexa
