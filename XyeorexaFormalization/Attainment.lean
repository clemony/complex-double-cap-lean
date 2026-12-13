import XyeorexaFormalization.CapLaw
import XyeorexaFormalization.Coordinates
import XyeorexaFormalization.Variation
/-! From plane area to normalized sphere mass, attainment, and Montina's conjecture. -/
noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Xyeorexa
open CapLaw (productBall productRadialCap radialCap transverseSq)

theorem cone_volume_of_product {k : ℕ} {r : ℝ}
    (hp : volume (productRadialCap k r) = ENNReal.ofReal (r^k) * volume (productBall k)) :
    volume (radialCap k r) = ENNReal.ofReal (r^k) * volume (ball (0 : Vec (k+1)) 1) := by
  have hs (x : Vec (k+1)) :
      ‖x 0‖ ^ 2 + transverseSq (fun j : Fin k => x j.succ) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    rfl
  have ht (x : Vec (k+1)) : ‖x‖^2 < 1 ↔ ‖x‖ < 1 := by
    simp
  have h₁ : splitCoord k ⁻¹' productBall k = ball (0 : Vec (k+1)) 1 := by
    ext x
    simp only [mem_preimage, splitCoord_apply, productBall, mem_ofPred_eq, hs, ht,
      mem_ball, dist_zero_right]
  have h₂ : splitCoord k ⁻¹' productRadialCap k r = radialCap k r := by
    ext x
    simp only [mem_preimage, splitCoord_apply, productRadialCap, radialCap, mem_ofPred_eq, hs, ht]
  rw [← h₂, ← h₁]
  exact splitCoord_ratio _ _ hp

theorem cap_mass_of_product {k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hp : volume (productRadialCap k r) = ENNReal.ofReal (r^k) * volume (productBall k)) :
    (σ (k+1)).real (cap k r) = r^k := by
  let S := (volume : Measure (Vec (k+1))).toSphere
  have h₀ : S univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume)
  have h₁ : S (cap k r) = S univ * ENNReal.ofReal (r^k) := by
    change (volume : Measure (CapLaw.Ambient k)).toSphere (CapLaw.cap k r) =
      (volume : Measure (CapLaw.Ambient k)).toSphere univ * _
    rw [CapLaw.cap_measure_eq_cone, measure_sdiff_null (measure_singleton _),
      cone_volume_of_product hp, Measure.toSphere_apply_univ]
    ac_rfl
  change ((S univ)⁻¹ • S : Measure (UnitVec (k+1))).real (cap k r) = _
  rw [measureReal_def, smul_apply, smul_eq_mul, h₁,
    ENNReal.inv_mul_cancel_left h₀ (measure_ne_top _ _), ENNReal.toReal_ofReal (pow_nonneg hr _)]


theorem cap_distribution (n : ℕ) : CapDistribution n := by
  intro r hr
  rcases hr.1.eq_or_lt with h | h
  · subst r
    have he : cap (n+1) 0 = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have hu : ‖x.val 0‖ ^ 2 ≤ 1 := by
        simpa [overlap, basisPoint, EuclideanSpace.inner_single_left] using
          overlap_le (basisPoint (0 : Fin (n+2))) x
      change 1 - 0 < ‖x.val 0‖ ^ 2 at hx
      linarith
    simp [he]
  · exact cap_mass_of_product h.le (CapLaw.volume_productRadialCap h hr.2)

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

/-- Three open mathematical premises in dimensions d ≥ 3. -/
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
