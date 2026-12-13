/- Adapted from LeanShadow, InvariantPairMeasure, Apache-2.0.
   Unitary actions on projectors and the squared-overlap orbit invariant.
   See third_party/LeanShadow for provenance. -/
import XyeorexaFormalization.RayOrbit
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

noncomputable section
open Set Filter MeasureTheory
namespace Xyeorexa.PairOrbit
variable {n : ℕ}

def diagonal (U : Frame (n+2)) (z : Ray (n+2) × Ray (n+2)) :=
  (rotateRay U z.1, rotateRay U z.2)

theorem diagonal_continuous : Continuous (fun z : Frame (n+2) ×
    (Ray (n+2) × Ray (n+2)) => diagonal z.1 z.2) := by
  exact (rotateRay_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (rotateRay_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

abbrev GramRange (n : ℕ) := Set.range (@rayDist (n+2))

instance : CompactSpace (GramRange n) :=
  isCompact_iff_compactSpace.mp (isCompact_range rayDist_cont)

def quotient : C(Ray (n+2) × Ray (n+2), GramRange n) :=
  ⟨fun z => ⟨rayDist z, ⟨z, rfl⟩⟩, rayDist_cont.subtype_mk _⟩

theorem quotientMap : Topology.IsQuotientMap (quotient (n := n)) :=
  Topology.IsQuotientMap.of_surjective_continuous
    (fun ⟨t, ht⟩ => by obtain ⟨z, rfl⟩ := ht; exact ⟨z, rfl⟩) quotient.continuous

def translated (f : C(Ray (n+2) × Ray (n+2), ℝ)) :
    C(Frame (n+2), C(Ray (n+2) × Ray (n+2), ℝ)) :=
  (f.comp ⟨_, diagonal_continuous⟩).curry

def average (f : C(Ray (n+2) × Ray (n+2), ℝ)) : C(Ray (n+2) × Ray (n+2), ℝ) :=
  ∫ R, translated f R ∂haar (n+2)

theorem average_apply (f : C(Ray (n+2) × Ray (n+2), ℝ)) (z : Ray (n+2) × Ray (n+2)) :
    average f z = ∫ R, f (diagonal R z) ∂haar (n+2) :=
  ContinuousMap.integral_apply
    (f := ⇑(translated f)) (μ := haar (n+2))
    ((translated f).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) z

theorem average_invariant (f : C(Ray (n+2) × Ray (n+2), ℝ))
    (S : Frame (n+2)) (z : Ray (n+2) × Ray (n+2)) :
    average f (diagonal S z) = average f z := by
  rw [average_apply, average_apply]
  have hm : Measurable (fun R : Frame (n+2) => f (diagonal R z)) :=
    (f.continuous.comp (diagonal_continuous.comp (continuous_id.prodMk continuous_const))).measurable
  have he := integral_map (μ := haar (n+2)) (continuous_mul_const S).measurable.aemeasurable
    hm.aestronglyMeasurable
  rw [right_invariance] at he
  simpa only [diagonal, rotateRay_mul] using he.symm

theorem average_factors (f : C(Ray (n+2) × Ray (n+2), ℝ)) :
    Function.FactorsThrough (average f) (quotient (n := n)) := by
  intro z w h
  have hg : rayDist z = rayDist w := congrArg Subtype.val h
  obtain ⟨R,hR⟩ := rayDist_orbit z w hg
  have he : diagonal R z = w := hR
  rw [← he, average_invariant]

def descend (f : C(Ray (n+2) × Ray (n+2), ℝ)) : C(GramRange n, ℝ) :=
  quotientMap.lift (average f) (average_factors f)

theorem descend_quotient (f : C(Ray (n+2) × Ray (n+2), ℝ)) (z : Ray (n+2) × Ray (n+2)) :
    descend f (quotient z) = average f z :=
  congrArg (fun g : C(Ray (n+2) × Ray (n+2), ℝ) => g z)
    (quotientMap.lift_comp (average f) (average_factors f))

def Invariant (nu : Measure (Ray (n+2) × Ray (n+2))) : Prop :=
  ∀ R : Frame (n+2), MeasurePreserving (diagonal R) nu nu

theorem integral_average (nu : Measure (Ray (n+2) × Ray (n+2))) [IsFiniteMeasure nu]
    (hn : Invariant nu) (f : C(Ray (n+2) × Ray (n+2), ℝ)) :
    (∫ z, average f z ∂nu) = ∫ z, f z ∂nu := by
  simp_rw [average_apply]
  have hk : Integrable (fun z : (Ray (n+2) × Ray (n+2)) × Frame (n+2) =>
      f (diagonal z.2 z.1)) (nu.prod (haar (n+2))) :=
    memLp_one_iff_integrable.mp
      ((⟨_, f.continuous.comp (diagonal_continuous.comp continuous_swap)⟩ :
        C((Ray (n+2) × Ray (n+2)) × Frame (n+2), ℝ)).memLp ℝ (p := 1) (μ := nu.prod (haar (n+2))))
  rw [integral_integral_swap hk]
  have he (R : Frame (n+2)) :
      (∫ z, f (diagonal R z) ∂nu) = ∫ z, f z ∂nu :=
    by
      rw [← integral_map (hn R).measurable.aemeasurable f.continuous.aestronglyMeasurable,
        (hn R).map_eq]
  simp_rw [he]
  simp

/-- The one-dimensional Gram distribution determines a diagonally invariant finite measure. -/
theorem ext_of_gram (nu eta : Measure (Ray (n+2) × Ray (n+2)))
    [IsFiniteMeasure nu] [IsFiniteMeasure eta] (hn : Invariant nu) (he : Invariant eta)
    (hg : nu.map rayDist = eta.map rayDist) : nu = eta := by
  have hq : nu.map quotient = eta.map quotient := by
    apply (MeasurableEmbedding.subtype_coe (isCompact_range rayDist_cont).measurableSet).map_injective
    rw [Measure.map_map measurable_subtype_coe quotient.continuous.measurable,
      Measure.map_map measurable_subtype_coe quotient.continuous.measurable]
    exact hg
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let fc : C(Ray (n+2) × Ray (n+2), ℝ) := f.toContinuousMap
  calc
    (∫ z, f z ∂nu) = ∫ z, average fc z ∂nu := (integral_average nu hn fc).symm
    _ = ∫ t, descend fc t ∂nu.map quotient := by
      rw [integral_map quotient.continuous.measurable.aemeasurable
        (descend fc).continuous.aestronglyMeasurable]
      simp_rw [descend_quotient]
    _ = ∫ t, descend fc t ∂eta.map quotient := by rw [hq]
    _ = ∫ z, average fc z ∂eta := by
      rw [integral_map quotient.continuous.measurable.aemeasurable
        (descend fc).continuous.aestronglyMeasurable]
      simp_rw [descend_quotient]
    _ = ∫ z, f z ∂eta := integral_average eta he fc

end Xyeorexa.PairOrbit
