import XyeorexaFormalization.PairOrbit
import XyeorexaFormalization.SamplePairing
/-! Invariant weighted product and the two independent conditional draws. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Xyeorexa
open PairOrbit
variable {n : ℕ}

private theorem density_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) {g : X → Y} (hg : Measurable g)
    {k : Y → ℝ≥0∞} (hk : Measurable k) :
    (m.withDensity (fun x => k (g x))).map g = (m.map g).withDensity k := by
  ext A hA
  rw [Measure.map_apply hg hA, withDensity_apply _ (hg hA), withDensity_apply _ hA,
    setLIntegral_map hA hk hg]

theorem rayDist_prod (n : ℕ) :
    ((μ (n+2)).prod (μ (n+2))).map rayDist = rho n := by
  ext A hA
  rw [Measure.map_apply rayDist_cont.measurable hA,
    Measure.prod_apply (rayDist_cont.measurable hA)]
  have he (x : Ray (n+2)) :
      μ (n+2) (Prod.mk x ⁻¹' (rayDist ⁻¹' A)) = rho n A := by
    have hm : Measurable (fun y => rayDist (x,y)) :=
      (rayDist_cont (d := n+2)).measurable.comp ((measurable_const (a := x)).prodMk measurable_id)
    rw [← rayDist_law x, Measure.map_apply hm hA]
    rfl
  simp_rw [he]
  simp

def weightedPair (j : ℕ) : Measure (Ray (j+3) × Ray (j+3)) :=
  ((μ (j+3)).prod (μ (j+3))).withDensity (fun z => ENNReal.ofReal (radialKernel j (rayDist z)))

theorem weighted_radial (j : ℕ) : (weightedPair j).map rayDist = rho j := by
  unfold weightedPair
  exact (density_map _ rayDist_cont.measurable (radialKernel_meas j).ennreal_ofReal).trans
    (by rw [rayDist_prod (j+1), rho_density])

instance weighted_prob (j : ℕ) : IsProbabilityMeasure (weightedPair j) := by
  constructor
  have h := congrArg (fun m : Measure ℝ => m univ) (weighted_radial j)
  simpa only [Measure.map_apply rayDist_cont.measurable MeasurableSet.univ, preimage_univ,
    measure_univ] using h

theorem weighted_invariant (j : ℕ) : Invariant (n := j+1) (weightedPair j) := by
  intro U
  let H := rotateRay_preserving U
  have hp : MeasurePreserving (PairOrbit.diagonal U) ((μ (j+3)).prod (μ (j+3)))
      ((μ (j+3)).prod (μ (j+3))) := H.prod H
  let k := fun z : Ray (j+3) × Ray (j+3) => ENNReal.ofReal (radialKernel j (rayDist z))
  have hk : Measurable k := (radialKernel_meas j).ennreal_ofReal.comp rayDist_cont.measurable
  have he : (fun z => k (PairOrbit.diagonal U z)) = k := by
    funext z
    simp only [k, PairOrbit.diagonal, rayDist_invariant]
  have h := density_map ((μ (j+3)).prod (μ (j+3))) hp.measurable hk
  rw [hp.map_eq, he] at h
  exact ⟨hp.measurable,h⟩

theorem twoStep_invariant (n : ℕ) : Invariant (twoStep n) := by
  intro U
  have hs := σ_invariant U
  let : SFinite (σ (n+2)) := by infer_instance
  let : SFinite (μ (n+2)) := by infer_instance
  have hp := (rotateRay_preserving U).prod (hs.prod hs)
  have hd : Measurable (PairOrbit.diagonal U) := (rotateRay_preserving U).measurable.prodMap
    (rotateRay_preserving U).measurable
  refine ⟨hd, ?_⟩
  have hm := Draw.twice_meas (sampleRay_meas (d := n+2))
  rw [twoStep, Measure.map_map hd hm]
  have he : PairOrbit.diagonal U ∘ Draw.twice sampleRay =
      Draw.twice sampleRay ∘ Prod.map (rotateRay U) (Prod.map (act U) (act U)) := by
    funext q
    rcases q with ⟨x,y,z⟩
    simp only [Function.comp_apply, Prod.map_apply, PairOrbit.diagonal, Draw.twice, sampleRay_rotate]
  rw [he, ← Measure.map_map hm hp.measurable, hp.map_eq]

theorem funk_sq_density {j : ℕ} (h : (twoStep (j+1)).map rayDist = rho j) :
    twoStep (j+1) = weightedPair j :=
  ext_of_gram _ _ (twoStep_invariant _) (weighted_invariant j) (h.trans (weighted_radial j).symm)

theorem funk_sq_integral {j : ℕ} (h : (twoStep (j+1)).map rayDist = rho j)
    (u v : Lp ℝ 2 (μ (j+3))) :
    inner ℝ u (((funk (j+1)).comp (funk (j+1))) v) =
      ∫ z, radialKernel j (rayDist z) * (u z.1 * v z.2) ∂(μ (j+3)).prod (μ (j+3)) := by
  rw [funk_sq_pairing, funk_sq_density h, weightedPair,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun z : Ray (j+3) × Ray (j+3) => ENNReal.ofReal
        (radialKernel j (rayDist z))) from
        (radialKernel_meas j).ennreal_ofReal.comp rayDist_cont.measurable)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (radialKernel_nonneg _ _), smul_eq_mul]

end Xyeorexa
