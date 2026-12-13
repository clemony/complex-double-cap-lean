import XyeorexaFormalization.RayOrbit

/-! Conditional sampling at a projective point. No measurable selection of a phase is needed. -/
noncomputable section
open Set MeasureTheory
namespace Xyeorexa
variable {d n : ℕ}

private def residual (z : Ray d × UnitVec d) : Vec d :=
  orthoPart (ray_surjective z.1).choose z.2.val

private theorem residual_ray (x y : UnitVec d) :
    residual (ray x,y) = orthoPart x y.val := by
  obtain ⟨c,hc,he⟩ := (ray_eq_iff _ _).mp (ray_surjective (ray x)).choose_spec
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  simp only [residual, orthoPart, he, inner_smul_left]
  rw [smul_comm _ c, ← mul_smul, ← mul_assoc, show c * (starRingEnd ℂ) c = 1 from hcc, one_mul]

private theorem residual_cont : Continuous (@residual d) := by
  have hq : Topology.IsQuotientMap (Prod.map (@ray d) (id : UnitVec d → _)) :=
    .of_surjective_continuous (Function.Surjective.prodMap ray_surjective Function.surjective_id)
      (ray_continuous.prodMap continuous_id)
  rw [hq.continuous_iff, show residual ∘ Prod.map (@ray d) id =
    fun z => orthoPart z.1 z.2.val from funext (fun _ => residual_ray _ _)]
  unfold orthoPart
  fun_prop

def sampleRay (z : Ray d × UnitVec d) : Ray d := by
  classical
  exact if residual z = 0 then z.1 else ray (directUnit z.2 (residual z))

theorem sampleRay_ray (x y : UnitVec d) :
    sampleRay (ray x,y) = ray (directUnit x (orthoPart x y.val)) := by
  unfold sampleRay
  simp only [residual_ray]
  by_cases hz : orthoPart x y.val = 0
  · simp [hz, directUnit]
  · rw [ite_eq_right hz]
    apply congrArg ray
    exact Subtype.ext ((directUnit_val _ _ hz).trans (directUnit_val _ _ hz).symm)

theorem sampleRay_meas : Measurable (@sampleRay d) := by
  classical
  have hg : Measurable (fun z : Ray d × UnitVec d => directUnit z.2 (residual z)) := by
    apply Measurable.subtype_mk (f := fun z : Ray d × UnitVec d => (directUnit z.2 (residual z)).val)
    have he : (fun z : Ray d × UnitVec d => (directUnit z.2 (residual z)).val) =
        fun z => if residual z = 0 then z.2.val else ‖residual z‖⁻¹ • residual z := by
      funext z
      by_cases hz : residual z = 0
      · simp [directUnit, hz]
      rw [directUnit_val _ _ hz, ite_eq_right hz]
    rw [he]
    exact Measurable.ite (isClosed_eq residual_cont continuous_const).measurableSet
      (measurable_subtype_coe.comp measurable_snd)
      (residual_cont.norm.measurable.inv.smul residual_cont.measurable)
  exact Measurable.ite (isClosed_eq residual_cont continuous_const).measurableSet
    measurable_fst (ray_continuous.measurable.comp hg)

theorem sampleRay_map (n : ℕ) :
    MeasurePreserving (fun z => (z.1, sampleRay z)) ((μ (n+2)).prod (σ (n+2))) (ν n) := by
  let : SFinite (σ (n+2)) := by infer_instance
  have hp : MeasurePreserving (Prod.map (@ray (n+2)) id) ((σ (n+2)).prod (σ (n+2)))
      ((μ (n+2)).prod (σ (n+2))) :=
    (ray_preserving (n+2)).prod (MeasurePreserving.id (σ (n+2)))
  have hm := (measurable_fst.prodMk (sampleRay_meas (d := n+2)))
  refine ⟨hm, ?_⟩
  rw [← hp.map_eq, Measure.map_map hm hp.measurable]
  have he : (fun z : Ray (n+2) × UnitVec (n+2) => (z.1, sampleRay z)) ∘ Prod.map ray id =
      gramPair := by
    ext1 z
    change (ray z.1,sampleRay (ray z.1,z.2)) = _
    rw [sampleRay_ray]
    rfl
  rw [he, (gram_law n).map_eq]

theorem sampleRay_law (n : ℕ) :
    MeasurePreserving sampleRay ((μ (n+2)).prod (σ (n+2))) (μ (n+2)) :=
  (snd_law n).comp (sampleRay_map n)

theorem sampleRay_rotate (U : Frame d) (x : Ray d) (y : UnitVec d) :
    sampleRay (rotateRay U x, act U y) = rotateRay U (sampleRay (x,y)) := by
  obtain ⟨x,rfl⟩ := ray_surjective x
  simp only [rotateRay_ray, sampleRay_ray]
  exact congrArg Prod.snd (gram_act U x y)

end Xyeorexa
