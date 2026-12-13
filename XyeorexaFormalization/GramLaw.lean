import XyeorexaFormalization.Gram

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Xyeorexa

theorem frame_sends_orthogonal_pair {n : ℕ}
    (x z : UnitVec (n+2)) (hxz : inner ℂ x.val z.val = 0) :
    ∃ V : Frame (n+2), act V (basisPoint 0) = x ∧ act V (basisPoint 1) = z := by
  let d := n + 2
  let v : Fin d → Vec d := fun i => if i = 0 then x.val else if i = 1 then z.val else 0
  have hv : Orthonormal ℂ (({(0 : Fin d), 1} : Set (Fin d)).domRestrict v) := by
    refine ⟨?_, ?_⟩
    · intro i
      have hi := i.property
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with hi | hi
      · simp [v, hi, unit_norm x]
      · simp [v, hi, unit_norm z]
    · intro i j hij
      have hi := i.property
      have hj := j.property
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact False.elim (hij (Subtype.ext (hi.trans hj.symm)))
      · simpa [v, hi, hj] using hxz
      · have hzx : inner ℂ z.val x.val = 0 := by
          rw [← inner_conj_symm, hxz, map_zero]
        simpa [v, hi, hj] using hzx
      · exact False.elim (hij (Subtype.ext (hi.trans hj.symm)))
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨Unitary.linearIsometryEquiv.symm b.repr.symm, ?_, ?_⟩
  · apply Subtype.ext
    exact (b.repr_symm_single 0).trans (hb 0 (by simp [d]))
  · apply Subtype.ext
    exact (b.repr_symm_single 1).trans (hb 1 (by simp [d]))

theorem orthogonal_pair_law {n : ℕ}
    (x z : UnitVec (n+2)) (hxz : inner ℂ x.val z.val = 0) :
    MeasurePreserving (fun U : Frame (n+2) => (ray (act U x), ray (act U z)))
      (haar (n+2)) (ν n) := by
  obtain ⟨V, h0, h1⟩ := frame_sends_orthogonal_pair x z hxz
  have hV : MeasurePreserving (· * V) (haar (n+2)) (haar (n+2)) :=
    ⟨(continuous_mul_const V).measurable, right_invariance V⟩
  have heq : (fun U : Frame (n+2) => (ray (act U x), ray (act U z))) =
      pair n ∘ (· * V) := by
    funext U
    simp [pair, column, act_mul, h0, h1]
  rw [heq]
  exact (pair_law n).comp hV

private def gramFrameImage {n : ℕ} (U : Frame (n+2))
    (p : UnitVec (n+2) × UnitVec (n+2)) : Ray (n+2) × Ray (n+2) :=
  gramPair (act U p.1, act U p.2)

private theorem gramFrameImage_measurable {n : ℕ} :
    Measurable (fun z : Frame (n+2) × (UnitVec (n+2) × UnitVec (n+2)) =>
      gramFrameImage z.1 z.2) := by
  have hact : Continuous (fun z : Frame (n+2) × (UnitVec (n+2) × UnitVec (n+2)) =>
      (act z.1 z.2.1, act z.1 z.2.2)) := by
    exact
      (act_continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (act_continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  exact (gram_measurable.comp hact.measurable)

theorem gram_law (n : ℕ) :
    MeasurePreserving (@gramPair (n+2)) ((σ (n+2)).prod (σ (n+2))) (ν n) := by
  have hmap : Measurable (@gramPair (n+2)) := gram_measurable
  refine ⟨hmap, ?_⟩
  ext A hA
  rw [Measure.map_apply hmap hA]
  let f (U : Frame (n+2)) (p : UnitVec (n+2) × UnitVec (n+2)) :=
    gramFrameImage U p
  let T : Set (Frame (n+2) × (UnitVec (n+2) × UnitVec (n+2))) :=
    {z | f z.1 z.2 ∈ A}
  have hT : MeasurableSet T := by
    exact hA.preimage gramFrameImage_measurable
  let g (p : UnitVec (n+2) × UnitVec (n+2)) : ℝ≥0∞ :=
    haar (n+2) ((fun U : Frame (n+2) => (U, p)) ⁻¹' T)
  have hg : Measurable g := by
    exact measurable_measure_prodMk_right hT
  have hdouble :
      (∫⁻ p, g p ∂((σ (n+2)).prod (σ (n+2)))) =
        ∫⁻ U, (σ (n+2)).prod (σ (n+2)) (Prod.mk U ⁻¹' T) ∂haar (n+2) := by
    have heq := (Measure.prod_apply_symm (μ := haar (n+2))
      (ν := (σ (n+2)).prod (σ (n+2))) hT).symm.trans
        (Measure.prod_apply hT)
    simpa [g] using heq
  have hUsection (U : Frame (n+2)) :
      (σ (n+2)).prod (σ (n+2)) (Prod.mk U ⁻¹' T) =
        (σ (n+2)).prod (σ (n+2)) (@gramPair (n+2) ⁻¹' A) := by
    let a := Prod.map (act U) (act U)
    have ha : MeasurePreserving a ((σ (n+2)).prod (σ (n+2)))
        ((σ (n+2)).prod (σ (n+2))) :=
      (σ_invariant U).prod (σ_invariant U)
    have hpre : MeasurableSet (@gramPair (n+2) ⁻¹' A) := hA.preimage hmap
    change (σ (n+2)).prod (σ (n+2)) (a ⁻¹' (@gramPair (n+2) ⁻¹' A)) = _
    exact ha.measure_preimage hpre.nullMeasurableSet
  have hdoubleRight :
      (∫⁻ p, g p ∂((σ (n+2)).prod (σ (n+2)))) =
        (σ (n+2)).prod (σ (n+2)) (@gramPair (n+2) ⁻¹' A) := by
    rw [hdouble]
    calc
      _ = ∫⁻ U, (σ (n+2)).prod (σ (n+2)) (@gramPair (n+2) ⁻¹' A) ∂haar (n+2) := by
        apply lintegral_congr
        intro U
        exact hUsection U
      _ = _ := by simp [lintegral_const]
  have hbase :
      (σ (n+2)).prod (σ (n+2)) (@gramPair (n+2) ⁻¹' A) = ν n A := by
    have hsection (x y : UnitVec (n+2)) (hy : orthoPart x y.val ≠ 0) :
        g (x, y) = ν n A := by
      let z := directUnit x (orthoPart x y.val)
      have hpair := orthogonal_pair_law x z (gram_orthogonal x y hy)
      have heq : (fun U : Frame (n+2) => gramFrameImage U (x, y)) =
          (fun U => (ray (act U x), ray (act U z))) := by
        funext U
        change gramPair (act U x, act U y) = _
        exact gram_act U x y
      change haar (n+2) ((fun U : Frame (n+2) => gramFrameImage U (x, y)) ⁻¹' A) = ν n A
      rw [heq]
      exact hpair.measure_preimage hA.nullMeasurableSet
    have hiterated :
        (∫⁻ p, g p ∂((σ (n+2)).prod (σ (n+2)))) = ν n A := by
      rw [MeasureTheory.lintegral_prod g hg.aemeasurable]
      have hinner (x : UnitVec (n+2)) :
          (∫⁻ y, g (x, y) ∂σ (n+2)) = ν n A := by
        calc
          (∫⁻ y, g (x, y) ∂σ (n+2)) = ∫⁻ y, ν n A ∂σ (n+2) := by
            apply lintegral_congr_ae
            filter_upwards [orthoPart_ae x] with y hy
            exact hsection x y hy
          _ = ν n A := by simp [lintegral_const]
      rw [show (fun x : UnitVec (n+2) => ∫⁻ y, g (x, y) ∂σ (n+2)) =
          fun _ => ν n A from funext hinner]
      simp [lintegral_const]
    calc
      _ = ∫⁻ p, g p ∂((σ (n+2)).prod (σ (n+2))) := hdoubleRight.symm
      _ = ν n A := hiterated
  exact hbase

end Xyeorexa
end
