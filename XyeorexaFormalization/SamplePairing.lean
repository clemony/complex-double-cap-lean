import XyeorexaFormalization.RaySample

/-! The L² operator represented by a common centre and two independent conditional draws. -/
noncomputable section
open Set MeasureTheory Filter ShadowVerification
namespace Xyeorexa
namespace Draw
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {s : Measure Y} [IsProbabilityMeasure m] [IsProbabilityMeasure s]
    {p : Measure (X × X)} {b : X × Y → X}

theorem integral_push {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {ν : Measure X}
    {g : Z → X} (h : MeasurePreserving g μ ν) (f : X → ℝ) (hf : Measurable f) :
    (∫ z, f (g z) ∂μ) = ∫ x, f x ∂ν :=
  (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [h.map_eq])

theorem sample_ae (hb : MeasurePreserving (fun z => (z.1,b z)) (m.prod s) p)
    (_hf : MeasurePreserving Prod.fst p m) (hs : MeasurePreserving Prod.snd p m)
    (T : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m)
    (ht : ∀ u v, inner ℝ u (T v) = ∫ z, u z.1 * v z.2 ∂p)
    (v : Lp ℝ 2 m) : ⇑(T v) =ᵐ[m] fun x => ∫ y, v (b (x,y)) ∂s := by
  have hp : MeasurePreserving b (m.prod s) m := hs.comp hb
  have hi : Integrable (fun z => v (b z)) (m.prod s) :=
    ((Lp.memLp v).comp_measurePreserving hp).integrable (by norm_num)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => ((Lp.memLp (T v)).integrable (by norm_num)).integrableOn)
    (fun _ _ _ => hi.integral_prod_left.integrableOn) ?_
  intro A hA _
  let u := WeakIndicators.indicator m A hA
  have hu : ∀ᵐ z ∂m.prod s, u z.1 = A.indicator (fun _ => 1) z.1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae (WeakIndicators.indicator_ae m A hA)
  rw [WeakIndicators.integral_eq_inner m _ _ hA, real_inner_comm, ht]
  calc
    _ = ∫ z, u z.1 * v (b z) ∂m.prod s :=
      (integral_push hb (fun z => u z.1 * v z.2)
        (((Lp.stronglyMeasurable u).measurable.comp measurable_fst).mul
          ((Lp.stronglyMeasurable v).measurable.comp measurable_snd))).symm
    _ = ∫ z, (A ×ˢ (univ : Set Y)).indicator (fun z => v (b z)) z ∂m.prod s := by
      apply integral_congr_ae
      filter_upwards [hu] with z hz
      by_cases h : z.1 ∈ A <;> simp [hz, h]
    _ = _ := by
      rw [integral_indicator (hA.prod MeasurableSet.univ), setIntegral_prod _ hi.integrableOn]
      simp

def twice (b : X × Y → X) (z : X × Y × Y) : X × X :=
  (b (z.1,z.2.1), b (z.1,z.2.2))

theorem twice_meas (hb : Measurable b) : Measurable (twice b) :=
  (hb.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (hb.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem square_pairing (hb : MeasurePreserving (fun z => (z.1,b z)) (m.prod s) p)
    (hf : MeasurePreserving Prod.fst p m) (hs : MeasurePreserving Prod.snd p m)
    (T : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m)
    (ht : ∀ u v, inner ℝ u (T v) = ∫ z, u z.1 * v z.2 ∂p)
    (hts : T.toLinearMap.IsSymmetric) (u v : Lp ℝ 2 m) :
    inner ℝ u ((T.comp T) v) = ∫ z, u z.1 * v z.2 ∂(m.prod (s.prod s)).map (twice b) := by
  have hp : MeasurePreserving b (m.prod s) m := hs.comp hb
  have h₁ : MeasurePreserving (fun z : X × Y × Y => b (z.1,z.2.1)) (m.prod (s.prod s)) m :=
    hp.comp ((MeasurePreserving.id m).prod measurePreserving_fst)
  have h₂ : MeasurePreserving (fun z : X × Y × Y => b (z.1,z.2.2)) (m.prod (s.prod s)) m :=
    hp.comp ((MeasurePreserving.id m).prod measurePreserving_snd)
  have hi : Integrable (fun z => u (twice b z).1 * v (twice b z).2) (m.prod (s.prod s)) :=
    ((Lp.memLp u).comp_measurePreserving h₁).integrable_mul
      ((Lp.memLp v).comp_measurePreserving h₂)
  have hm : Measurable (fun z : X × X => u z.1 * v z.2) :=
    ((Lp.stronglyMeasurable u).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  have he : inner ℝ u ((T.comp T) v) = inner ℝ (T u) (T v) := (hts u (T v)).symm
  rw [he, L2.inner_def, integral_map (twice_meas hp.measurable).aemeasurable
    hm.aestronglyMeasurable, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [sample_ae hb hf hs T ht u, sample_ae hb hf hs T ht v] with x hx hy
  rw [show (∫ z, u (twice b (x,z)).1 * v (twice b (x,z)).2 ∂s.prod s) = _ from
    integral_prod_mul (fun y => u (b (x,y))) (fun y => v (b (x,y)))]
  simp only [hx, hy, Real.inner_apply]

end Draw

def twoStep (n : ℕ) : Measure (Ray (n+2) × Ray (n+2)) :=
  ((μ (n+2)).prod ((σ (n+2)).prod (σ (n+2)))).map (Draw.twice sampleRay)

instance twoStep_prob (n : ℕ) : IsProbabilityMeasure (twoStep n) :=
  ⟨by rw [twoStep, Measure.map_apply (Draw.twice_meas sampleRay_meas) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem funk_sq_pairing (n : ℕ) (u v : Lp ℝ 2 (μ (n+2))) :
    inner ℝ u (((funk n).comp (funk n)) v) = ∫ z, u z.1 * v z.2 ∂twoStep n :=
  Draw.square_pairing (sampleRay_map n) (fst_law n) (snd_law n) _ (funk_pairing n)
    (funk_symmetric n) u v

end Xyeorexa
