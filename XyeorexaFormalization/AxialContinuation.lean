import XyeorexaFormalization.HaarMean
import XyeorexaFormalization.Nonconstant

/-! Local flatness forces global constancy on each real axial line. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Xyeorexa
variable {d : ℕ}

theorem analytic_axialMap (z : UnitVec d) (t : ℝ) : AnalyticAt ℝ (axialMap z) t := by
  change AnalyticAt ℝ (fun u : ℝ =>
    (1:EndC d) + (Real.exp u - 1) • (innerSL ℂ z.val).smulRight z.val) t
  exact analyticAt_const.add ((analyticAt_rexp.sub analyticAt_const).smul analyticAt_const)

theorem area_not_flat [NeZero d] (A : Set (Ray d)) (ha : MeasurableSet A)
    (hi : (μ d).real A ∈ Ioo (0:ℝ) 1)
    (hf : ∀ T : Change d, AnalyticAt ℝ (massFn A) T.toContinuousLinearMap) :
    ¬ delta A =ᶠ[𝓝 0] 0 := by
  intro hz
  obtain ⟨z,t,ht⟩ := axial_nonconstant A ha hi
  have hg : AnalyticOnNhd ℝ (fun s => massFn A (axialMap z s)) univ := by
    intro s _
    have he : AnalyticAt ℝ (massFn A) (axialMap z s) := hf (axial z s)
    exact he.comp (analytic_axialMap z s)
  have h0 : axialMap z 0 = 1 := ContinuousLinearMap.ext (axialMap_zero z)
  have hlim : Tendsto (fun u => axialMap z u - 1) (𝓝 0) (𝓝 0) := by
    simpa only [Pi.sub_def, h0, sub_self] using
      ((analytic_axialMap z 0).continuousAt.sub (continuousAt_const (y := (1:EndC d)))).tendsto
  have heq : (fun s => massFn A (axialMap z s)) =ᶠ[𝓝 0] (fun _ => (μ d).real A) := by
    filter_upwards [hlim.eventually hz] with s hs
    change massFn A (1+(axialMap z s - 1)) - (μ d).real A = 0 at hs
    rw [add_comm, sub_add_cancel] at hs
    exact sub_eq_zero.mp hs
  apply ht
  rw [← axial_mass _ ha, ← massFn_apply _ ha]
  exact hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (mem_univ _) heq (mem_univ t)

theorem delta_analytic {A : Set (Ray d)} (hf : AnalyticAt ℝ (massFn A) 1) :
    AnalyticAt ℝ (delta A) 0 := by
  have ha : AnalyticAt ℝ (fun X : EndC d => 1+X) 0 := analyticAt_const.add analyticAt_id
  have he : AnalyticAt ℝ (massFn A) (1+0) := by simpa
  exact (he.comp ha).sub analyticAt_const

theorem gain_analytic {A B : Set (Ray d)} (c : ℝ) (hf : AnalyticAt ℝ (massFn A) 1)
    (hg : AnalyticAt ℝ (massFn B) 1) : AnalyticAt ℝ (linearGain A B c) 0 := by
  have ha : AnalyticAt ℝ (fun X : EndC d => 1+X) 0 := analyticAt_const.add analyticAt_id
  have he : AnalyticAt ℝ (massFn B ∘ dualOp) (1+0) := by
    have hi : AnalyticAt ℝ (massFn B) (dualOp 1) := by simpa
    rw [add_zero]
    exact hi.comp dual_analytic
  exact (analyticAt_const.mul (delta_analytic hf)).add ((he.comp ha).sub analyticAt_const)

end Xyeorexa
