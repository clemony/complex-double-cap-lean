import XyeorexaFormalization.CapLaw
import XyeorexaFormalization.Coordinates
import XyeorexaFormalization.Caps
/-! From complex disk area to normalized cap mass, independent of the variational argument. -/
noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Xyeorexa
open CapLaw (productBall productRadialCap radialCap transverseSq)

def CapDistribution (n : ℕ) : Prop :=
  ∀ r ∈ Icc (0:ℝ) 1, (σ (n+2)).real (cap (n+1) r) = r^(n+1)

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

end Xyeorexa
