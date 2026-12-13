import XyeorexaFormalization.Gram
import XyeorexaFormalization.Projective

/-! Transport through the conditional Gram–Schmidt law on the sphere. -/
noncomputable section
open MeasureTheory Set
namespace Xyeorexa
variable {d n : ℕ}

theorem direct_of_pos (x : UnitVec d) {v : Vec d} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    (directUnit x (r • v)).val = NormedSpace.normalize v := by
  rw [directUnit_val _ _ (smul_ne_zero hr.ne' hv)]
  exact NormedSpace.normalize_smul_of_pos hr v

theorem turn_gram (x y : UnitVec d) (T U L : Change d)
    (hL : ∀ v, orthoPart (turn T x) (L v) = U (orthoPart x v))
    (hy : orthoPart x y.val ≠ 0) :
    gramPair (turn T x, turn L y) =
      Prod.map (rayTurn T) (rayTurn U) (gramPair (x,y)) := by
  have hu : U (orthoPart x y.val) ≠ 0 := by simpa using hy
  have he (w : UnitVec d) (v : Vec d) (r : ℝ) :
      orthoPart w (r • v) = r • orthoPart w v := by
    rw [← Complex.coe_smul r v, ← Complex.coe_smul r (orthoPart w v)]
    simp only [orthoPart, inner_smul_right, smul_sub, smul_smul]
  have hp : 0 < ‖L y.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (by simpa using unit_ne_zero y))
  have ht : directUnit (turn T x) (orthoPart (turn T x) (turn L y).val) =
      turn U (directUnit x (orthoPart x y.val)) := by
    apply Subtype.ext
    rw [turn_val L, he, hL, direct_of_pos _ hu hp, turn_val, directUnit_val _ _ hy]
    change _ = NormedSpace.normalize (U (‖orthoPart x y.val‖⁻¹ • orthoPart x y.val))
    rw [show U (‖orthoPart x y.val‖⁻¹ • orthoPart x y.val) =
      ‖orthoPart x y.val‖⁻¹ • U (orthoPart x y.val) from (U.restrictScalars ℝ).map_smul _ _,
      NormedSpace.normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy))]
  simp only [gramPair, Prod.map_apply, rayTurn_apply, ht]

theorem transported_null
    (law : MeasurePreserving (@gramPair (n+2)) ((σ (n+2)).prod (σ (n+2))) (ν n))
    (T U : Change (n+2))
    (hl : ∀ x : UnitVec (n+2), ∃ L : Change (n+2),
      ∀ v, orthoPart (turn T x) (L v) = U (orthoPart x v)) :
    QuasiMeasurePreserving (Prod.map (rayTurn T) (rayTurn U)) (ν n) (ν n) := by
  let f := Prod.map (rayTurn T) (rayTurn U)
  have hf : Measurable f := (rayTurn_cont T).measurable.prodMap (rayTurn_cont U).measurable
  refine ⟨hf.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro S hs h0
  rw [Measure.map_apply hf hs, ← law.measure_preimage (hf hs).nullMeasurableSet]
  have h : ∀ᵐ p ∂(σ (n+2)).prod (σ (n+2)), gramPair p ∉ S := by
    rw [ae_iff]
    simpa only [not_not, preimage] using
      (law.quasiMeasurePreserving.preimage_null h0)
  have h' : ∀ᵐ p ∂(σ (n+2)).prod (σ (n+2)), f (gramPair p) ∉ S := by
    apply (Measure.ae_prod_iff_ae_ae ((hf.comp gram_measurable) hs).compl).mpr
    filter_upwards [(turn_quasi T).ae (Measure.ae_ae_of_ae_prod h)] with x hx
    obtain ⟨L,hL⟩ := hl x
    filter_upwards [(turn_quasi L).ae hx, orthoPart_ae x] with y hy hne
    rw [turn_gram x y T U L hL hne] at hy
    exact hy
  rw [ae_iff] at h'
  simpa only [not_not, f, preimage, mem_ofPred_eq] using h'

end Xyeorexa
