import XyeorexaFormalization.WeightedPair
/-! Recover the overlap law of two conditional draws before the invariant measure comparison. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Xyeorexa

set_option maxHeartbeats 1200000 in
theorem twoStep_radial_of_fiber (j : ℕ)
    (h : ∀ x p : UnitVec (j+3), inner ℂ x.val p.val = 0 →
      (σ (j+3)).map (fun y => radial p (directUnit x (orthoPart x y.val))) = rho j) :
    (twoStep (j+1)).map rayDist = rho j := by
  let m := σ (j+3)
  let f := @rayDist (j+3) ∘ Draw.twice sampleRay
  have hf : Measurable f := rayDist_cont.measurable.comp (Draw.twice_meas sampleRay_meas)
  ext A hA
  rw [twoStep, Measure.map_map rayDist_cont.measurable (Draw.twice_meas sampleRay_meas),
    Measure.map_apply hf hA, Measure.prod_apply (hf hA)]
  have hs (r : Ray (j+3)) : (m.prod m) (Prod.mk r ⁻¹' (f ⁻¹' A)) = rho j A := by
    obtain ⟨x,rfl⟩ := ray_surjective r
    rw [Measure.prod_apply ((hf hA).preimage measurable_prodMk_left)]
    have he : (fun y => m (Prod.mk y ⁻¹' (Prod.mk (ray x) ⁻¹' (f ⁻¹' A)))) =ᵐ[m]
        fun _ => rho j A := by
      filter_upwards [orthoPart_ae x] with y hy
      let p := directUnit x (orthoPart x y.val)
      have hh : Measurable (fun z : UnitVec (j+3) => radial p (directUnit x (orthoPart x z.val))) := by
        have hh' : Measurable (fun z => f (ray x,y,z)) :=
          hf.comp (measurable_prodMk_left.comp measurable_prodMk_left)
        simpa only [f, Function.comp_apply, Draw.twice, sampleRay_ray, rayDist_ray] using hh'
      rw [← h x p (gram_orthogonal _ _ hy), Measure.map_apply hh hA]
      apply congrArg m
      ext z
      simp only [mem_preimage, f, Function.comp_apply, Draw.twice, sampleRay_ray, rayDist_ray, p]
    rw [lintegral_congr_ae he]
    simp [m]
  change ∫⁻ r, (m.prod m) (Prod.mk r ⁻¹' (f ⁻¹' A)) ∂μ (j+3) = rho j A
  simp [hs]

end Xyeorexa
