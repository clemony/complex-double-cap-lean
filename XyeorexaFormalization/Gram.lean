import XyeorexaFormalization.Attainment
import XyeorexaFormalization.ClosedCaps
noncomputable section
open MeasureTheory Set Metric
namespace Xyeorexa
variable {d : ℕ}

/-- The component of v in the complex orthogonal complement of x. -/
def orthoPart (x : UnitVec d) (v : Vec d) : Vec d :=
  v - (inner ℂ x.val v) • x.val

/-- Normalize when nonzero. The value at zero is only a measurable convention. -/
def directUnit (x : UnitVec d) (v : Vec d) : UnitVec d := by
  classical
  exact if hv : v = 0 then x else
    ⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.mpr
      (NormedSpace.norm_normalize hv)⟩

def gramPair (p : UnitVec d × UnitVec d) : Ray d × Ray d :=
  (ray p.1, ray (directUnit p.1 (orthoPart p.1 p.2.val)))

theorem directUnit_val (x : UnitVec d) (v : Vec d) (hv : v ≠ 0) :
    (directUnit x v).val = ‖v‖⁻¹ • v := by
  rw [directUnit, dite_eq_right hv]
  rfl

theorem gram_measurable : Measurable (@gramPair d) := by
  classical
  let f := fun p : UnitVec d × UnitVec d => orthoPart p.1 p.2.val
  have hf : Continuous f := by unfold f orthoPart; fun_prop
  have hg : Measurable (fun p : UnitVec d × UnitVec d => directUnit p.1 (f p)) := by
    apply Measurable.subtype_mk (f := fun p : UnitVec d × UnitVec d => (directUnit p.1 (f p)).val)
    have he : (fun p : UnitVec d × UnitVec d => (directUnit p.1 (f p)).val) =
        fun p => if f p = 0 then p.1.val else ‖f p‖⁻¹ • f p := by
      ext1 p
      by_cases hp : f p = 0
      · simp [directUnit, hp]
      · rw [directUnit_val _ _ hp, ite_eq_right hp]
    change Measurable (fun p : UnitVec d × UnitVec d => (directUnit p.1 (f p)).val)
    rw [he]
    exact Measurable.ite (isClosed_eq hf continuous_const).measurableSet
      (measurable_subtype_coe.comp measurable_fst) (hf.norm.measurable.inv.smul hf.measurable)
  exact (ray_continuous.measurable.comp measurable_fst).prodMk (ray_continuous.measurable.comp hg)

theorem orthoPart_ae {n : ℕ} (x : UnitVec (n+2)) : ∀ᵐ y ∂σ (n+2), orthoPart x y.val ≠ 0 := by
  have hc := closed_cap_mass (cap_distribution n) x (left_mem_Icc.mpr zero_le_one)
  have h0 : μ (n+2) (closedRayCap x 0) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    simpa using hc
  rw [ae_iff]
  apply measure_mono_null _ ((ray_preserving _).quasiMeasurePreserving.preimage_null h0)
  intro y hy
  have he : y.val = inner ℂ x.val y.val • x.val := sub_eq_zero.mp (not_not.mp hy)
  have hn : ‖inner ℂ x.val y.val‖ = 1 := by simpa [norm_smul] using (congrArg norm he).symm
  exact ⟨y, show 1 - (0 : ℝ) ≤ ‖inner ℂ x.val y.val‖ ^ 2 by simp [hn], rfl⟩

theorem gram_orthogonal (x y : UnitVec d) (h : orthoPart x y.val ≠ 0) :
    inner ℂ x.val (directUnit x (orthoPart x y.val)).val = 0 := by
  rw [directUnit_val _ _ h, ← Complex.coe_smul, inner_smul_right]
  simp [orthoPart, inner_sub_right, inner_smul_right]

theorem gram_act (U : Frame d) (x y : UnitVec d) :
    gramPair (act U x, act U y) = (ray (act U x), ray (act U (directUnit x (orthoPart x y.val)))) := by
  have he : orthoPart (act U x) (act U y).val = U.val (orthoPart x y.val) := by
    simp [act, orthoPart, Unitary.inner_map_map]
  suffices h : directUnit (act U x) (orthoPart (act U x) (act U y).val) =
      act U (directUnit x (orthoPart x y.val)) by simp only [gramPair, h]
  rw [he]
  by_cases hz : orthoPart x y.val = 0
  · simp [hz, directUnit]
  have hU : U.val (orthoPart x y.val) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [Unitary.norm_map]; exact norm_ne_zero_iff.mpr hz)
  apply Subtype.ext
  rw [directUnit_val _ _ hU, Unitary.norm_map]
  change _ = U.val (directUnit x (orthoPart x y.val)).val
  rw [directUnit_val _ _ hz]
  exact ((U.val.restrictScalars ℝ).map_smul _ _).symm

end Xyeorexa
