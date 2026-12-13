import XyeorexaFormalization.MovingDerivatives
import XyeorexaFormalization.HaarMean
import XyeorexaFormalization.PairedHessian

/-! The two derivatives at *each* point of the chart are moments of the moved sets. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Xyeorexa
open Orders HermitianAlgebra
variable {d : ℕ}

open scoped Classical in
def moved (A : Set (Ray d)) (T : EndC d) : Set (Ray d) :=
  if h : IsUnit T then rayTurn (asChange h) '' A else A

theorem moved_eq (A : Set (Ray d)) {T : EndC d} (ht : IsUnit T) :
    moved A T = rayTurn (asChange ht) '' A := dite_eq_left ht

theorem moved_meas {A : Set (Ray d)} (ha : MeasurableSet A) {T : EndC d} (ht : IsUnit T) :
    MeasurableSet (moved A T) := by
  rw [moved_eq _ ht]
  exact rayTurn_meas _ ha

@[simp] theorem moved_one (A : Set (Ray d)) : moved A 1 = A := by
  rw [moved_eq _ isUnit_one]
  suffices rayTurn (asChange (isUnit_one (M := EndC d))) = id by rw [this, image_id]
  funext p
  obtain ⟨x,rfl⟩ := ray_surjective p
  rw [rayTurn_apply, id_eq]
  apply congrArg ray
  apply Subtype.ext
  rw [turn_val, asChange_apply]
  change ‖x.val‖⁻¹ • x.val = x.val
  simp

theorem rayTurn_trans (T S : Change d) :
    rayTurn (T.trans S) = rayTurn S ∘ rayTurn T := by
  funext p
  obtain ⟨x,rfl⟩ := ray_surjective p
  rw [Function.comp_apply, rayTurn_apply, rayTurn_apply, rayTurn_apply]
  apply congrArg ray
  apply Subtype.ext
  change NormedSpace.normalize (S (T x.val)) =
    NormedSpace.normalize ((S.restrictScalars ℝ) (‖T x.val‖⁻¹ • T x.val))
  have ht : T x.val ≠ 0 := by simpa using T.injective.ne (unit_ne_zero x)
  rw [map_smul, NormedSpace.normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr ht))]
  rfl

theorem massFn_mul [NeZero d] {A : Set (Ray d)} (ha : MeasurableSet A)
    {T : EndC d} (ht : IsUnit T) (S : Change d) :
    massFn A (S.toContinuousLinearMap * T) = (μ d).real (rayTurn S '' moved A T) := by
  have he : ((asChange ht).trans S).toContinuousLinearMap = S.toContinuousLinearMap * T := by
    ext1 v
    change S (asChange ht v) = S (T v)
    rw [asChange_apply]
  rw [← he, massFn_apply _ ha, rayTurn_trans, image_comp, moved_eq _ ht]

theorem orbit_change (H : CMat d) (X : EndC d) (t : ℝ) :
    1 + orbit (complexGen H) X t = (hermFlow H t).toContinuousLinearMap * (1+X) := by
  rw [orbit, add_comm, sub_add_cancel]
  exact congrArg (· * (1+X)) (show NormedSpace.exp (t • complexGen H) =
    (hermFlow H t).toContinuousLinearMap from
    ContinuousLinearMap.ext (fun v => (hermFlow_exp_apply H t v).symm))

theorem TwoDerivs.sub_const_mul {f : ℝ → ℝ} {a b : ℝ} (h : TwoDerivs f a b) (s c : ℝ) :
    TwoDerivs (fun t => c * (f t - s)) (c*a) (c*b) := by
  refine ⟨?_, (h.first.sub_const s).const_mul c, (h.second.const_mul c).congr_of_eventuallyEq ?_⟩
  · filter_upwards [h.nearby] with t ht
    exact (ht.sub_const s).const_mul c
  · filter_upwards [h.nearby] with t ht
    exact ((ht.hasDerivAt.sub_const s).const_mul c).deriv

variable [NeZero d] {A B : Set (Ray d)} {X : EndC d}

theorem along_delta (ha : MeasurableSet A) (hx : IsUnit (1+X))
    (hf : AnalyticAt ℝ (delta A) X) (H : CMat d) (h : H.IsHermitian) (ht : H.trace = 0) :
    along (delta A) (complexGen H) X = firstMass (moved A (1+X)) H := by
  rw [← orbit_first hf]
  have he : delta A ∘ orbit (complexGen H) X =
      fun t => (μ d).real (rayTurn (hermFlow H t) '' moved A (1+X)) - (μ d).real A := by
    funext t
    rw [Function.comp_apply, delta, orbit_change, massFn_mul ha hx]
  rw [he]
  exact ((volume_image_derivs _ (moved_meas ha hx) H h ht).first.sub_const _).deriv

theorem along_gain (ha : MeasurableSet A) (hb : MeasurableSet B) (hx : IsUnit (1+X))
    {c : ℝ} (hf : AnalyticAt ℝ (linearGain A B c) X)
    (H : CMat d) (h : H.IsHermitian) (ht : H.trace = 0) :
    along (linearGain A B c) (complexGen H) X =
      c * firstMass (moved A (1+X)) H - firstMass (moved B (dualOp (1+X))) H ∧
    along (along (linearGain A B c) (complexGen H)) (complexGen H) X =
      c * secondMass (moved A (1+X)) H + secondMass (moved B (dualOp (1+X))) H := by
  have hA := (volume_image_derivs _ (moved_meas ha hx) H h ht).sub_const_mul ((μ d).real A) c
  have hB := (volume_image_derivs _ (moved_meas hb (dual_unit hx)) H h ht).reverse.sub_const_mul
    ((μ d).real B) 1
  simp only [one_mul] at hB
  have he : linearGain A B c ∘ orbit (complexGen H) X = fun t =>
      c * ((μ d).real (rayTurn (hermFlow H t) '' moved A (1+X)) - (μ d).real A) +
      ((μ d).real (rayTurn (hermFlow H (-t)) '' moved B (dualOp (1+X))) - (μ d).real B) := by
    funext t
    have hu := change_unit (hermFlow H t)
    have hd : dualOp (hermFlow H t).toContinuousLinearMap = (hermFlow H (-t)).toContinuousLinearMap :=
      dual_unique hu (hermFlow_dual _ h t)
    rw [Function.comp_apply, linearGain, delta, orbit_change, dual_mul hu, hd,
      massFn_mul ha hx, massFn_mul hb (dual_unit hx)]
  rw [← orbit_second hf, ← orbit_first hf, he, sub_eq_add_neg]
  exact ⟨(hA.add hB).first.deriv, (hA.add hB).second.deriv⟩

end Xyeorexa
