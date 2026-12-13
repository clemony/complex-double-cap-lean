import XyeorexaFormalization.CapProbability

noncomputable section
open Set MeasureTheory
namespace Xyeorexa

private theorem rayCap_subset_closedRayCap {d : ℕ} (z : UnitVec d) (r : ℝ) :
    rayCap z r ⊆ closedRayCap z r := by
  rintro y ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  change 1 - r < ‖inner ℂ z.val x.val‖ ^ 2 at hx
  change 1 - r ≤ ‖inner ℂ z.val x.val‖ ^ 2
  exact hx.le

private theorem closedRayCap_subset_rayCap_of_lt {d : ℕ} (z : UnitVec d)
    {r s : ℝ} (hrs : r < s) : closedRayCap z r ⊆ rayCap z s := by
  rintro y ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  change 1 - r ≤ ‖inner ℂ z.val x.val‖ ^ 2 at hx
  change 1 - s < ‖inner ℂ z.val x.val‖ ^ 2
  linarith

/-- The closed complex cap has the same exact mass as its open boundary convention. -/
theorem closed_cap_mass {n : ℕ} (hc : CapDistribution n) (z : UnitVec (n+2))
    {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (μ (n+2)).real (closedRayCap z r) = r^(n+1) := by
  have : NeZero (n+2) := ⟨by omega⟩
  let a := (μ (n+2)).real (closedRayCap z r)
  have hlo : r^(n+1) ≤ a := by
    calc
      r^(n+1) = (μ (n+2)).real (rayCap z r) := by
        rw [rayCap_measure z r, hc r hr]
      _ ≤ a := measureReal_mono (rayCap_subset_closedRayCap z r)
  have hup : ∀ s ∈ Icc (0:ℝ) 1, r < s → a ≤ s^(n+1) := by
    intro s hs hrs
    calc
      a ≤ (μ (n+2)).real (rayCap z s) :=
        measureReal_mono (closedRayCap_subset_rayCap_of_lt z hrs)
      _ = s^(n+1) := by rw [rayCap_measure z s, hc s hs]
  change a = r^(n+1)
  by_cases hr1 : r = 1
  · subst r
    have htop : a ≤ 1 := by
      dsimp [a]
      calc
        _ ≤ (μ (n+2)).real univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp
    have hlow1 : 1 ≤ a := by simpa using hlo
    simpa using le_antisymm htop hlow1
  · have hrlt : r < 1 := lt_of_le_of_ne hr.2 hr1
    apply le_antisymm
    · by_contra hnot
      have hstrict : r^(n+1) < a := lt_of_not_ge hnot
      let U : Set ℝ := {s | s^(n+1) < a}
      have hUopen : IsOpen U := by
        dsimp [U]
        exact isOpen_lt (continuous_id.pow _) continuous_const
      have hrU : r ∈ U := by simpa [U] using hstrict
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds hrU)
      let δ := min ε (1-r)
      let s := r + δ/2
      have hδ : 0 < δ := lt_min hε (sub_pos.mpr hrlt)
      have hs_gt : r < s := by dsimp [s]; linarith
      have hs_lt : s < 1 := by
        dsimp [s, δ]
        have hδle : min ε (1-r) ≤ 1-r := min_le_right _ _
        linarith
      have hsball : s ∈ Metric.ball r ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        dsimp [s]
        have hδε : δ ≤ ε := min_le_left _ _
        have heq : r + δ/2 - r = δ/2 := by ring
        rw [heq, abs_of_nonneg (by positivity : 0 ≤ δ/2)]
        linarith
      have hsa : s^(n+1) < a := hball hsball
      have hsIcc : s ∈ Icc (0:ℝ) 1 := ⟨le_trans hr.1 hs_gt.le, hs_lt.le⟩
      have hbound := hup s hsIcc hs_gt
      linarith
    · exact hlo

end Xyeorexa
end
