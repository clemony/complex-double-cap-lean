import XyeorexaFormalization.AreaModel
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.Units

noncomputable section
open MeasureTheory Set Filter
open scoped ContinuousMap Topology
namespace Xyeorexa

variable {d : ℕ}

/-- Evaluate an operator simultaneously at every point of the unit sphere. -/
def evalUnitCLM (d : ℕ) : EndC d →L[ℝ] C(UnitVec d, Vec d) := by
  let L : EndC d →ₗ[ℝ] C(UnitVec d, Vec d) := {
    toFun := fun T => ⟨fun x => T x.val, T.continuous.comp continuous_subtype_val⟩
    map_add' := by intro T U; ext x; simp
    map_smul' := by intro c T; ext x; simp
  }
  refine L.mkContinuous 1 ?_
  intro T
  rw [one_mul]
  apply (ContinuousMap.norm_le (L T) (by positivity)).2
  intro x
  calc
    ‖T x.val‖ ≤ ‖T‖ * ‖x.val‖ := ContinuousLinearMap.le_opNorm T x.val
    _ = ‖T‖ := by rw [unit_norm, mul_one]

/-- Real coordinate of a vector-valued continuous function on the sphere. -/
def realCoord (i : Fin d) : C(UnitVec d, Vec d) →L[ℝ] C(UnitVec d, ℝ) :=
  ContinuousLinearMap.compLeftContinuous ℝ (UnitVec d)
    ((Complex.reCLM).comp (PiLp.proj 2 (fun _ : Fin d => ℂ) i))

/-- Imaginary coordinate of a vector-valued continuous function on the sphere. -/
def imagCoord (i : Fin d) : C(UnitVec d, Vec d) →L[ℝ] C(UnitVec d, ℝ) :=
  ContinuousLinearMap.compLeftContinuous ℝ (UnitVec d)
    ((Complex.imCLM).comp (PiLp.proj 2 (fun _ : Fin d => ℂ) i))

/-- The squared norm of `T x` as a continuous function of `x`. -/
def energy (T : EndC d) : C(UnitVec d, ℝ) :=
  ∑ i : Fin d, ((realCoord i (evalUnitCLM d T)) ^ 2 +
    (imagCoord i (evalUnitCLM d T)) ^ 2)

private def energyAnalyticTerm (i : Fin d) : EndC d → C(UnitVec d, ℝ) := fun T =>
  (realCoord i (evalUnitCLM d T)) ^ 2 + (imagCoord i (evalUnitCLM d T)) ^ 2

private theorem energyAnalyticTerm_analytic (i : Fin d) (T : EndC d) :
    AnalyticAt ℝ (energyAnalyticTerm (d := d) i) T := by
  change AnalyticAt ℝ (fun S : EndC d =>
    (realCoord i (evalUnitCLM d S)) ^ 2 + (imagCoord i (evalUnitCLM d S)) ^ 2) T
  let uRe := (realCoord i).comp (evalUnitCLM d)
  let uIm := (imagCoord i).comp (evalUnitCLM d)
  have hRe : AnalyticAt ℝ
      (fun S : EndC d => (realCoord i (evalUnitCLM d S)) ^ 2) T := by
    change AnalyticAt ℝ (fun S : EndC d => (uRe S) ^ 2) T
    exact (analyticAt_id (𝕜 := ℝ) (E := C(UnitVec d, ℝ)) (z := uRe T)).pow 2
      |>.compContinuousLinearMap (u := uRe)
  have hIm : AnalyticAt ℝ
      (fun S : EndC d => (imagCoord i (evalUnitCLM d S)) ^ 2) T := by
    change AnalyticAt ℝ (fun S : EndC d => (uIm S) ^ 2) T
    exact (analyticAt_id (𝕜 := ℝ) (E := C(UnitVec d, ℝ)) (z := uIm T)).pow 2
      |>.compContinuousLinearMap (u := uIm)
  exact hRe.add hIm

private theorem energy_analytic (T : EndC d) : AnalyticAt ℝ (energy (d := d)) T := by
  classical
  suffices h : ∀ s : Finset (Fin d),
      AnalyticAt ℝ (fun S : EndC d => ∑ j ∈ s, energyAnalyticTerm (d := d) j S) T by
    change AnalyticAt ℝ (fun S : EndC d =>
      ∑ i : Fin d, energyAnalyticTerm (d := d) i S) T
    exact h (Finset.univ : Finset (Fin d))
  intro s
  induction s using Finset.induction_on with
  | empty =>
      simpa using (analyticAt_const (x := T) (v := (0 : C(UnitVec d, ℝ))))
  | @insert i s hi ih =>
      convert (energyAnalyticTerm_analytic (d := d) i T).add ih using 1
      funext S
      simp [Finset.sum_insert, hi]

theorem energy_apply (T : EndC d) (x : UnitVec d) :
    energy T x = ‖T x.val‖ ^ 2 := by
  classical
  calc
    energy T x = ∑ i : Fin d, Complex.normSq (T x.val i) := by
      simp [energy, realCoord, imagCoord, evalUnitCLM, Complex.normSq_apply,
        Finset.sum_add_distrib, pow_two]
    _ = ∑ i : Fin d, ‖T x.val i‖ ^ 2 := by simp [Complex.sq_norm]
    _ = ‖T x.val‖ ^ 2 := (EuclideanSpace.norm_sq_eq (T x.val)).symm

private theorem continuousFunction_integrable [NeZero d] (f : C(UnitVec d, ℝ)) :
    Integrable (fun x : UnitVec d => f x) (σ d) := by
  change Integrable (BoundedContinuousFunction.mkOfCompact f) (σ d)
  exact BoundedContinuousFunction.integrable (σ d) (BoundedContinuousFunction.mkOfCompact f)

/-- Integration over a fixed sphere subset, as a bounded real linear functional. -/
def sphereIntegralCLM [NeZero d] (S : Set (UnitVec d)) :
    C(UnitVec d, ℝ) →L[ℝ] ℝ := by
  let L : C(UnitVec d, ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x in S, f x ∂σ d
    map_add' := by
      intro f g
      change ∫ x, (f x + g x) ∂(σ d).restrict S = _
      exact integral_add (continuousFunction_integrable (d := d) f).restrict
        (continuousFunction_integrable (d := d) g).restrict
    map_smul' := by
      intro c f
      change ∫ x, c • f x ∂(σ d).restrict S = _
      exact integral_smul c (fun x : UnitVec d => f x)
  }
  refine L.mkContinuous 1 ?_
  intro f
  rw [one_mul]
  calc
    ‖∫ x in S, f x ∂σ d‖ ≤ ‖f‖ * (σ d).real S :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top (σ d) S)
        (fun x hx => f.norm_coe_le_norm x)
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (norm_nonneg _)
    _ = ‖f‖ := by ring

@[simp] theorem sphereIntegralCLM_apply [NeZero d] (S : Set (UnitVec d))
    (f : C(UnitVec d, ℝ)) :
    sphereIntegralCLM (d := d) S f = ∫ x in S, f x ∂σ d := rfl

private def densityCandidate (T : EndC d) : C(UnitVec d, ℝ) :=
  Ring.inverse (energy T) ^ d

private def areaCandidate [NeZero d] (A : Set (Ray d)) (T : EndC d) : ℝ :=
  sphereIntegralCLM (d := d) (ray ⁻¹' A) (densityCandidate T) /
    sphereIntegralCLM (d := d) Set.univ (densityCandidate T)

private theorem continuousMap_inverse_apply {f : C(UnitVec d, ℝ)} (hf : IsUnit f)
    (x : UnitVec d) : (Ring.inverse f) x = (f x)⁻¹ := by
  let g := ContinuousMap.unitsLift.symm hf.unit
  have hval : ((g x : ℝˣ) : ℝ) = f x := by simp [g]
  have hu := ContinuousMap.unitsLift_symm_apply_apply_inv' hf.unit x
  have hfun : Ring.inverse (↑hf.unit : C(UnitVec d, ℝ)) = Ring.inverse f :=
    congrArg (fun q : C(UnitVec d, ℝ) => Ring.inverse q) hf.unit_spec
  rw [Ring.inverse_unit] at hfun
  calc
    (Ring.inverse f) x = (↑hf.unit⁻¹ : C(UnitVec d, ℝ)) x :=
      (congrArg (fun q : C(UnitVec d, ℝ) => q x) hfun).symm
    _ = ↑((g x)⁻¹) := hu.symm
    _ = ((g x : ℝˣ) : ℝ)⁻¹ := by simp
    _ = (f x)⁻¹ := by rw [hval]

private theorem densityCandidate_apply [NeZero d] (L : EndC d) (hunit : IsUnit L)
    (x : UnitVec d) : densityCandidate L x = ‖L x.val‖⁻¹ ^ (2*d) := by
  have hbij : Function.Bijective L :=
    (ContinuousLinearMap.isUnit_iff_bijective (f := L)).mp hunit
  have hTx (x : UnitVec d) : L x.val ≠ 0 := by
    intro hx
    exact unit_ne_zero x (hbij.injective (by simp [hx]))
  have hePos (x : UnitVec d) : energy L x ≠ 0 := by
    rw [energy_apply]
    apply pow_ne_zero
    exact norm_ne_zero_iff.mpr (hTx x)
  have he : IsUnit (energy L) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero (energy L)).2 hePos
  have hinv := continuousMap_inverse_apply (d := d) he x
  change (Ring.inverse (energy L) x) ^ d = _
  rw [hinv, energy_apply]
  rw [← inv_pow, ← pow_mul]

private theorem densityCandidate_analytic (T : EndC d)
    (hT : IsUnit T) : AnalyticAt ℝ (densityCandidate (d := d)) T := by
  have hbij := (ContinuousLinearMap.isUnit_iff_bijective (f := T)).mp hT
  have hePos (x : UnitVec d) : energy T x ≠ 0 := by
    rw [energy_apply]
    apply pow_ne_zero
    intro hx
    have hTx : T x.val = 0 := norm_eq_zero.mp hx
    exact unit_ne_zero x (hbij.injective (by simp [hTx]))
  have he : IsUnit (energy T) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero (energy T)).2 hePos
  have hinv : AnalyticAt ℝ (fun f : C(UnitVec d, ℝ) => Ring.inverse f ^ d) (energy T) :=
    (analyticAt_inverse (𝕜 := ℝ) (he.unit)).pow d
  change AnalyticAt ℝ (fun S : EndC d => Ring.inverse (energy S) ^ d) T
  exact hinv.comp (energy_analytic (d := d) T)

private theorem areaCandidate_eq_massFn [NeZero d] (A : Set (Ray d)) (T : EndC d)
    (hT : IsUnit T) : areaCandidate A T = massFn A T := by
  simp [areaCandidate, massFn, sphereIntegralCLM_apply, densityCandidate_apply T hT]

private theorem areaCandidate_analytic [NeZero d] (A : Set (Ray d)) (T : Change d) :
    AnalyticAt ℝ (areaCandidate (d := d) A) T.toContinuousLinearMap := by
  let L : EndC d := T.toContinuousLinearMap
  have hunit : IsUnit L := (ContinuousLinearMap.isUnit_iff_bijective (f := L)).mpr T.bijective
  have hdens := densityCandidate_analytic (d := d) L hunit
  let I₁ := sphereIntegralCLM (d := d) (ray ⁻¹' A)
  let I₂ := sphereIntegralCLM (d := d) (Set.univ : Set (UnitVec d))
  have hnum : AnalyticAt ℝ (fun S : EndC d => I₁ (densityCandidate S)) L :=
    (I₁.analyticAt (densityCandidate L)).comp hdens
  have hden : AnalyticAt ℝ (fun S : EndC d => I₂ (densityCandidate S)) L :=
    (I₂.analyticAt (densityCandidate L)).comp hdens
  have hden0 : I₂ (densityCandidate L) ≠ 0 := by
    have hpoint : I₂ (densityCandidate L) =
        ∫ x, ‖T x.val‖⁻¹ ^ (2*d) ∂σ d := by
      simp [I₂, L, sphereIntegralCLM_apply, densityCandidate_apply L hunit]
    have huniv : rayTurn T '' (Set.univ : Set (Ray d)) = Set.univ :=
      Set.image_univ_of_surjective (rayHomeo T).surjective
    let c : ℝ := ‖LinearMap.det (T : Vec d →ₗ[ℂ] Vec d)‖ ^ 2
    have hidentity : c * (∫ x, ‖T x.val‖⁻¹ ^ (2*d) ∂σ d) = 1 := by
      have hjac := ray_jacobian T (Set.univ : Set (Ray d)) MeasurableSet.univ
      simpa [c, huniv] using hjac.symm
    intro hzero
    rw [hpoint] at hzero
    rw [hzero, mul_zero] at hidentity
    norm_num at hidentity
  have hq := hnum.div hden hden0
  change AnalyticAt ℝ (fun S : EndC d => I₁ (densityCandidate S) /
    I₂ (densityCandidate S)) L at hq
  change AnalyticAt ℝ (fun S : EndC d => I₁ (densityCandidate S) /
    I₂ (densityCandidate S)) L
  exact hq

/-- On invertible complex linear maps, the normalized projective area is real analytic. -/
theorem massFn_analytic [NeZero d] (A : Set (Ray d))
    (T : Change d) : AnalyticAt ℝ (massFn A) T.toContinuousLinearMap := by
  let L : EndC d := T.toContinuousLinearMap
  have hunit : IsUnit L := (ContinuousLinearMap.isUnit_iff_bijective (f := L)).mpr T.bijective
  have hopen : {S : EndC d | IsUnit S} ∈ 𝓝 L :=
    Units.isOpen.mem_nhds hunit
  have hevent : areaCandidate A =ᶠ[𝓝 L] massFn A := by
    filter_upwards [hopen] with S hS
    exact areaCandidate_eq_massFn (d := d) A S hS
  have harea := areaCandidate_analytic (d := d) A T
  have hmass : AnalyticAt ℝ (massFn A) L := harea.congr hevent
  simpa [L] using hmass

end Xyeorexa
end
