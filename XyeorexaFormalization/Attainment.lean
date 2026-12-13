import XyeorexaFormalization.CapProbability
import XyeorexaFormalization.Variation
/-! Cap attainment, Montina's sphere problem, and variational reductions. -/
noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Xyeorexa

theorem sharp_pair (n : ℕ) : SharpPair n := by
  intro z r hr
  refine ⟨rayCap_open _ _, rayCap_open _ _, cap_pair_zero _ _, ?_, ?_⟩
  · rw [rayCap_measure, cap_distribution n _ hr]
  · rw [rayCap_measure, cap_distribution n _ ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩]

theorem sharp_pair_roots {n : ℕ} (z : UnitVec (n+2)) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    root n ((μ (n+2)).real (rayCap z r)) +
      root n ((μ (n+2)).real (rayCap z (1-r))) = 1 := by
  have h := sharp_pair n z r hr
  rw [h.2.2.2.1, h.2.2.2.2, root, root, one_div, ← Nat.cast_add_one,
    Real.pow_rpow_inv_natCast hr.1 (Nat.succ_ne_zero _),
    Real.pow_rpow_inv_natCast (sub_nonneg.mpr hr.2) (Nat.succ_ne_zero _)]
  ring

theorem montina_of_twoSet {n : ℕ} (ht : TwoSet n) : Montina (n+1) :=
  montina_of_twoSet_and_volume n ht (cap_distribution n _ ⟨by norm_num, by norm_num⟩)

theorem montina_two : Montina 1 := montina_of_twoSet twoSet_two

theorem montina_of_theorem3 (ht : Theorem3) : MontinaConjecture := by
  intro k
  cases k with
  | zero => exact montina_one
  | succ n => exact montina_of_twoSet (ht n)

theorem sharp_moment {n : ℕ} (A : Set (Ray (n+2)))
    (hA : NullMeasurableSet A (μ (n+2))) (z : UnitVec (n+2)) :
    axisMoment A z ≤ 2 * width n ((μ (n+2)).real A) :=
  moment_bound (cap_distribution n) A hA z

theorem sharp_moment_equality {n : ℕ} (A : Set (Ray (n+2)))
    (hA : MeasurableSet A) (z : UnitVec (n+2))
    (he : 2 * width n ((μ (n+2)).real A) ≤ axisMoment A z) :
    A =ᵐ[μ (n+2)] rayCap z (root n ((μ (n+2)).real A)) :=
  moment_rigidity (cap_distribution n) A hA z he

/-- Three sufficient premises for the inequality in dimensions d ≥ 3. -/
theorem twoSet_reduction (j : ℕ)
    (hk : IsCompactOperator ((funk (j+1)).comp (funk (j+1))))
    (hnz : Nonvanishing (j+1)) (hv : SecondVariation (j+1)) : TwoSet (j+1) :=
  twoSet_of_variation (cap_distribution _) (funk_compact_of_square _ hk) hnz hv

theorem rigidity_reduction (j : ℕ)
    (hk : IsCompactOperator ((funk (j+1)).comp (funk (j+1))))
    (hnz : Nonvanishing (j+1)) (hv : SecondVariation (j+1)) (hs : Stationarity (j+1)) :
    Rigidity j :=
  rigidity_of_variation j (cap_distribution _) hnz hv hs (twoSet_reduction j hk hnz hv)

end Xyeorexa
