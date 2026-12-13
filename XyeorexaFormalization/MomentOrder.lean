import XyeorexaFormalization.FlatDirections
import XyeorexaFormalization.OrderContraction
import XyeorexaFormalization.ContactOrder
import XyeorexaFormalization.AxialContinuation

/-!
One step of the order argument. The linearized gain vanishes through degree
2m−1. For m ≥ 2 its first and second moving derivatives are both O(‖X‖^m).
-/
noncomputable section
open MeasureTheory Filter Asymptotics
open scoped Topology
namespace Xyeorexa
open Orders HermitianAlgebra
variable {d : ℕ} [NeZero d] {A : Set (Ray d)}

theorem along_as_moment (ha : MeasurableSet A) (hf : AnalyticAt ℝ (delta A) 0) (Y : EndC d) :
    ∃ u : GenIndex d → ℝ, along (delta A) Y =ᶠ[𝓝 0]
      (fun X => firstMass (moved A (1+X)) (direction u)) := by
  obtain ⟨H,K,c,hH,htr,hK,rfl⟩ := tangent_decomposition Y
  obtain ⟨u,rfl⟩ := tracelessHermitian_eq_direction H hH htr
  refine ⟨u, ?_⟩
  filter_upwards [hf.eventually_analyticAt, near_unit d] with X hx hu
  rw [along_add, along_add, along_skew hx _ hK, along_scalar hx, add_zero, add_zero,
    along_delta ha hu hx _ hH htr]

theorem delta_zero (ha : MeasurableSet A) : delta A 0 = 0 := by
  rw [delta, add_zero, massFn_one A ha, sub_self]

theorem delta_two (ha : MeasurableSet A) (hf : AnalyticAt ℝ (delta A) 0)
    (hz : ∀ z, axisMoment A z = 0) : Vanish 2 (delta A) := by
  apply two_order hf (delta_zero ha)
  intro Y
  obtain ⟨u,hu⟩ := along_as_moment ha hf Y
  simpa only [add_zero, moved_one, first_zero ha hz] using hu.eq_of_nhds

theorem order_step {m : ℕ} (ha : MeasurableSet A) (hf : AnalyticAt ℝ (delta A) 0)
    (hd : Vanish (m+1) (delta A))
    (hM : ∀ u, Vanish (m+1) (fun X => firstMass (moved A (1+X)) (direction u))) :
    Vanish (m+2) (delta A) := by
  apply raise_moving hf (delta_zero ha) hd
  intro Y
  obtain ⟨u,hu⟩ := along_as_moment ha hf Y
  exact (hM u).congr' hu.symm EventuallyEq.rfl

variable {n m : ℕ} {A B : Set (Ray (n+2))} {h : ℝ → ℝ}

theorem moment_order
    (hn : 0 < n) (hm : 2 ≤ m) (hc : Contact n h A B)
    (ha : AnalyticAt ℝ (massFn A) 1) (hb : AnalyticAt ℝ (massFn B) 1)
    (hd : Vanish m (delta A)) :
    ∀ u, Vanish m (fun X => firstMass (moved A (1+X)) (direction u)) := by
  let c := deriv h ((μ (n+2)).real A)
  have hf := gain_analytic c ha hb
  have hU : Vanish (m+2) (linearGain A B c) :=
    lower (contact_order hc ha.continuousAt hf hd) (by omega)
  apply firstMass_vanish c hc.increasing.ne' hn (fun X => moved A (1+X))
    (fun X => moved B (dualOp (1+X)))
  · intro u
    have h₁ := along_order hf (lower hU (show m+1 ≤ m+2 by omega)) (complexGen (direction u))
    refine h₁.congr' ?_ EventuallyEq.rfl
    filter_upwards [hf.eventually_analyticAt, near_unit (n+2)] with X hx hu
    exact (along_gain hc.maximum.1 hc.maximum.2.1 hu hx _
      (direction_hermitian u) (direction_traceless u)).1
  · intro u
    let Y := complexGen (direction u)
    have h₂ := along_order (along_analytic hf Y) (along_order hf hU Y) Y
    refine h₂.congr' ?_ EventuallyEq.rfl
    filter_upwards [hf.eventually_analyticAt, near_unit (n+2)] with X hx hu
    exact (along_gain hc.maximum.1 hc.maximum.2.1 hu hx _
      (direction_hermitian u) (direction_traceless u)).2

end Xyeorexa
