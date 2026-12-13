import XyeorexaFormalization.Basic
import XyeorexaFormalization.Axial
import XyeorexaFormalization.Dilation
import XyeorexaFormalization.Paired
/-! The first variation is unconditional. Three additional premises suffice for both conclusions. -/
noncomputable section
open MeasureTheory Set
namespace Xyeorexa

theorem axial_mass {d : ℕ} [NeZero d] (A : Set (Ray d)) (ha : MeasurableSet A)
    (z : UnitVec d) (t : ℝ) :
    (μ d).real (rayTurn (axial z t) '' A) = axialArea A z t :=
  axialArea_image A ha z t _ (axial_apply z t) (axial_norm z t)

theorem first_variation {d : ℕ} [NeZero d] (A : Set (Ray d)) (ha : MeasurableSet A)
    (z : UnitVec d) :
    HasDerivAt (fun t => (μ d).real (rayTurn (axial z t) '' A)) (-axisMoment A z) 0 := by
  simp_rw [axial_mass A ha]
  exact dilation_integral A ha z

theorem stationarity (n : ℕ) : Stationarity n := by
  intro h A B hc z
  apply contact_derivative h A B hc z
  intro t
  have hA := hc.maximum.1
  have hB := hc.maximum.2.1
  rw [← axial_mass B hB, ← axial_mass A hA]
  exact hc.maximum.2.2.2 _ _
    (rayTurn_meas _ hA).nullMeasurableSet (rayTurn_meas _ hB).nullMeasurableSet
    (pair_zero_image _ _ (axial_dual z t) hc.maximum.2.2.1)

theorem interior_rigidity (j : ℕ)
    (hk : IsCompactOperator ((funk (j+1)).comp (funk (j+1))))
    (hnz : Nonvanishing (j+1)) (hv : SecondVariation (j+1)) : Rigidity j :=
  rigidity_reduction j hk hnz hv (stationarity _)

/-- The conditional reduction is instantiated without hypotheses in DoubleCap. -/
theorem full_reduction
    (hk : ∀ j, IsCompactOperator ((funk (j+1)).comp (funk (j+1))))
    (hnz : ∀ j, Nonvanishing (j+1)) (hv : ∀ j, SecondVariation (j+1)) :
    FullProjectiveClaim ∧ MontinaConjecture := by
  have ht : Theorem3 := by
    intro n
    cases n with
    | zero => exact twoSet_two
    | succ j => exact twoSet_reduction j (hk j) (hnz j) (hv j)
  exact ⟨⟨ht, sharp_pair, fun j => interior_rigidity j (hk j) (hnz j) (hv j)⟩,
    montina_of_theorem3 ht⟩

end Xyeorexa
