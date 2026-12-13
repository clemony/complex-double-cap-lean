import XyeorexaFormalization.Integrated
import XyeorexaFormalization.Axis
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
open MeasureTheory Matrix
open scoped Matrix.Norms.Elementwise ComplexOrder

namespace Xyeorexa.HermitianAlgebra

variable {d : ℕ} [NeZero d]

private def quadraticCLM (z : UnitVec d) : CMat d →L[ℂ] ℂ := by
  let e : CMat d ≃ₗ[ℂ] (Vec d →L[ℂ] Vec d) :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv
  let eL : CMat d ≃L[ℂ] (Vec d →L[ℂ] Vec d) :=
    e.toContinuousLinearEquivOfContinuous
      (LinearMap.continuous_of_finiteDimensional e.toLinearMap)
  exact (innerSL ℂ z.val).comp
    ((ContinuousLinearMap.apply ℂ (Vec d) z.val).comp eL.toContinuousLinearMap)

omit [NeZero d] in
theorem grad_term_eval (x z : UnitVec d) :
    inner ℂ z.val ((gradTerm x).toEuclideanLin z.val) =
      ((2 : ℂ) * (1 - (d : ℂ) * overlap z x)) := by
  have hp : Matrix.of (projector x) = Matrix.vecMulVec x.val.ofLp (star x.val.ofLp) := by
    ext i j
    simp [projector, Matrix.vecMulVec]
  have hmul : (Matrix.of (projector x)).toEuclideanLin z.val =
      (inner ℂ x.val z.val) • x.val := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hp, Matrix.vecMulVec_mulVec]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hgrad : (gradTerm x).toEuclideanLin =
      (2 : ℂ) • (Matrix.toEuclideanLin (1 : CMat d) -
        (d : ℂ) • Matrix.toEuclideanLin (Matrix.of (projector x))) := by
    unfold gradTerm
    rw [Matrix.toEuclideanLin.map_smul, sub_eq_add_neg,
      Matrix.toEuclideanLin.map_add, map_neg,
      Matrix.toEuclideanLin.map_smul]
    rfl
  have hone : (Matrix.toEuclideanLin (1 : CMat d)) z.val = z.val := by
    simp [Matrix.toEuclideanLin]
  have hz : inner ℂ z.val z.val = 1 := by
    rw [inner_self_eq_norm_sq_to_K, unit_norm z]
    norm_num
  have hcross : inner ℂ z.val ((inner ℂ x.val z.val) • x.val) =
      ‖inner ℂ z.val x.val‖ ^ 2 := by
    rw [inner_smul_right]
    have hc : inner ℂ x.val z.val = star (inner ℂ z.val x.val) :=
      (inner_conj_symm x.val z.val).symm
    rw [hc, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    norm_cast
  rw [hgrad, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, hone, hmul, inner_smul_right, inner_sub_right,
    inner_smul_right]
  simp only [hz, hcross, overlap]
  norm_cast

omit [NeZero d] in
private theorem gradTerm_cont : Continuous (gradTerm (d := d)) := by
  apply continuous_matrix
  intro i j
  simp only [gradTerm, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    projector, Matrix.one_apply]
  fun_prop

omit [NeZero d] in
private theorem gradTerm_hermitian (x : UnitVec d) : (gradTerm x).IsHermitian := by
  have hp : (Matrix.of (projector x)).IsHermitian := by
    ext i j
    simp [Matrix.of_apply, projector, Matrix.conjTranspose_apply, mul_comm]
  have hd : IsSelfAdjoint (d : ℂ) := by simp
  have htwo : IsSelfAdjoint (2 : ℂ) := by simp
  unfold gradTerm
  exact (Matrix.isHermitian_one.sub (hp.smul hd)).smul htwo

theorem grad_hermitian (A : Set (Ray d)) : (grad A).IsHermitian := by
  let S := ray ⁻¹' A
  let μS := (σ d).restrict S
  letI : NormedAddCommGroup (CMat d) := Matrix.normedAddCommGroup
  letI : NormedSpace ℂ (CMat d) := Matrix.normedSpace
  letI : ContinuousENorm (CMat d) := ⟨by
      change Continuous (fun M : CMat d => (‖M‖₊ : ENNReal))
      fun_prop⟩
  have hI : Integrable (gradTerm (d := d)) μS :=
    gradTerm_cont.integrable_of_hasCompactSupport
      (μ := μS) (HasCompactSupport.of_compactSpace _)
  have hentry (i j : Fin d) : (grad A) i j =
      ∫ x, gradTerm x i j ∂μS := by
    let e₁ : CMat d →L[ℂ] (Fin d → ℂ) := ContinuousLinearMap.proj i
    let e₂ : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    let e : CMat d →L[ℂ] ℂ := e₂.comp e₁
    calc
      (grad A) i j = e (grad A) := rfl
      _ = ∫ x, e (gradTerm x) ∂μS := (e.integral_comp_comm hI).symm
      _ = ∫ x, gradTerm x i j ∂μS := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => rfl
  change (grad A)ᴴ = grad A
  ext i j
  rw [Matrix.conjTranspose_apply, hentry j i, hentry i j, Complex.star_def,
    ← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    have ht := gradTerm_hermitian x
    exact congrFun (congrFun ht.eq i) j

theorem grad_eval (A : Set (Ray d)) (ha : MeasurableSet A) (z : UnitVec d) :
    inner ℂ z.val ((grad A).toEuclideanLin z.val) =
      ((-axisMoment A z : ℝ) : ℂ) := by
  let S := ray ⁻¹' A
  let μS := (σ d).restrict S
  letI : NormedAddCommGroup (CMat d) := Matrix.normedAddCommGroup
  letI : NormedSpace ℂ (CMat d) := Matrix.normedSpace
  letI : ContinuousENorm (CMat d) := ⟨by
      change Continuous (fun M : CMat d => (‖M‖₊ : ENNReal))
      fun_prop⟩
  have hI : Integrable (gradTerm (d := d)) μS :=
    gradTerm_cont.integrable_of_hasCompactSupport
      (μ := μS) (HasCompactSupport.of_compactSpace _)
  have hQ (M : CMat d) : quadraticCLM z M =
      inner ℂ z.val (M.toEuclideanLin z.val) := by
    change inner ℂ z.val
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M) z.val) = _
    change inner ℂ z.val
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M : Vec d →ₗ[ℂ] Vec d) z.val) = _
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  have hInt : inner ℂ z.val ((grad A).toEuclideanLin z.val) =
      ∫ x, inner ℂ z.val ((gradTerm x).toEuclideanLin z.val) ∂μS := by
    calc
      _ = quadraticCLM z (grad A) := (hQ (grad A)).symm
      _ = quadraticCLM z (∫ x, gradTerm x ∂μS) := by rfl
      _ = ∫ x, quadraticCLM z (gradTerm x) ∂μS :=
        (quadraticCLM z).integral_comp_comm hI |>.symm
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => hQ (gradTerm x)
  have hov : Integrable (overlap z) μS :=
    (overlap_cont z).integrable_of_hasCompactSupport
      (μ := μS) (HasCompactSupport.of_compactSpace _)
  let ovC : UnitVec d → ℂ := fun x => (overlap z x : ℂ)
  have hovC : Integrable ovC μS := by
    simpa [ovC] using Complex.ofRealCLM.integrable_comp hov
  have honeC : Integrable (fun _ : UnitVec d => (1 : ℂ)) μS := integrable_const _
  have hovCint : ∫ x, ovC x ∂μS = Complex.ofReal (∫ x, overlap z x ∂μS) := by
    exact integral_ofReal (𝕜 := ℂ) (μ := μS) (f := overlap z)
  have hsmulC : ∫ x, ((d : ℂ) • ovC) x ∂μS =
      (d : ℂ) • ∫ x, ovC x ∂μS := by
    simpa using (integral_smul (d : ℂ) ovC (μ := μS))
  have hcomplex :
      ∫ x, (2 : ℂ) * (1 - (d : ℂ) * (overlap z x : ℂ)) ∂μS =
        (2 : ℂ) * (Complex.ofReal ((σ d).real S) - (d : ℂ) *
          Complex.ofReal (∫ x, overlap z x ∂μS)) := by
    rw [integral_const_mul]
    change (2 : ℂ) * ∫ x,
      ((fun _ : UnitVec d => (1 : ℂ)) x - ((d : ℂ) • ovC) x) ∂μS = _
    rw [integral_sub honeC (hovC.smul (d : ℂ)), integral_const, hsmulC, hovCint]
    simp [μS, smul_eq_mul]
  have hmass : (σ d).real S = (μ d).real A := by
    exact (ray_preserving d).measureReal_preimage ha.nullMeasurableSet
  have hRestrict : ∫ x, overlap z x ∂μS = ∫ x in S, overlap z x ∂σ d := rfl
  rw [hInt, integral_congr_ae (Filter.Eventually.of_forall fun x => grad_term_eval x z)]
  rw [hcomplex, hmass, hRestrict]
  unfold axisMoment
  push_cast
  ring

theorem grad_axis (A : Set (Ray d)) (ha : MeasurableSet A) (z : UnitVec d)
    (hmax : ∀ w, axisMoment A w ≤ axisMoment A z) :
    (grad A).toEuclideanLin z.val = ((-axisMoment A z : ℝ) : ℂ) • z.val := by
  let c : ℝ := -axisMoment A z
  let M : CMat d := grad A
  let T : CMat d := M - (c : ℂ) • (1 : CMat d)
  have hM : M.IsHermitian := by
    simpa [M] using grad_hermitian A
  have hc : IsSelfAdjoint (c : ℂ) := by
    change star (c : ℂ) = (c : ℂ)
    simp [c]
  have hT : T.IsHermitian := by
    dsimp [T]
    exact hM.sub (Matrix.IsHermitian.smul (R := ℂ) Matrix.isHermitian_one hc)
  have hMmat : M = T + (c : ℂ) • (1 : CMat d) := by
    dsimp [T]
    module
  let b := hT.eigenvectorBasis
  have hb_norm (i : Fin d) : ‖b i‖ = 1 := by simp [b]
  have hb_eigen (i : Fin d) :
      T.toEuclideanLin (b i) = ((hT.eigenvalues i : ℝ) : ℂ) • b i := by
    ext j
    change (T *ᵥ (b i).ofLp) j = _
    rw [hT.mulVec_eigenvectorBasis]
    simp [b, Pi.smul_apply, Complex.real_smul]
  have hT_eigen_nonneg (i : Fin d) : 0 ≤ hT.eigenvalues i := by
    let w : UnitVec d := ⟨b i, mem_sphere_zero_iff_norm.mpr (hb_norm i)⟩
    have hMw : M.toEuclideanLin (b i) =
        ((c + hT.eigenvalues i : ℝ) : ℂ) • b i := by
      rw [hMmat, Matrix.toEuclideanLin.map_add, Matrix.toEuclideanLin.map_smul]
      rw [LinearMap.add_apply, LinearMap.smul_apply, hb_eigen i]
      have hone : (Matrix.toEuclideanLin (1 : CMat d)) (b i) = b i := by
        simp [Matrix.toEuclideanLin]
      rw [hone]
      module
    have hRay : inner ℂ (b i) (M.toEuclideanLin (b i)) =
        ((c + hT.eigenvalues i : ℝ) : ℂ) := by
      rw [hMw, inner_smul_right, inner_self_eq_norm_sq_to_K, hb_norm i]
      norm_num
    have hmoment := grad_eval A ha w
    have hEq : c + hT.eigenvalues i = -axisMoment A w := by
      rw [hRay] at hmoment
      exact_mod_cast hmoment
    have h := hmax w
    dsimp [c] at hEq
    linarith
  have hTpos : T.PosSemidef :=
    hT.posSemidef_iff_eigenvalues_nonneg.mpr hT_eigen_nonneg
  have hMzrel (v : Vec d) : M.toEuclideanLin v =
      T.toEuclideanLin v + (c : ℂ) • v := by
    rw [hMmat, Matrix.toEuclideanLin.map_add, Matrix.toEuclideanLin.map_smul]
    simp [LinearMap.add_apply, LinearMap.smul_apply, Matrix.toEuclideanLin]
  have hz_norm : inner ℂ z.val z.val = 1 := by
    rw [inner_self_eq_norm_sq_to_K, unit_norm z]
    norm_num
  have hz_quad : inner ℂ z.val (T.toEuclideanLin z.val) = 0 := by
    calc
      _ = inner ℂ z.val (M.toEuclideanLin z.val) - (c : ℂ) := by
        rw [hMzrel, inner_add_right, inner_smul_right, hz_norm]
        ring
      _ = _ := by rw [grad_eval A ha z]; simp [c]
  have hdot : inner ℂ z.val (T.toEuclideanLin z.val) =
      star z.val.ofLp ⬝ᵥ (T *ᵥ z.val.ofLp) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct_comm]
  have hkernel : T *ᵥ z.val.ofLp = 0 :=
    hTpos.dotProduct_mulVec_zero_iff.mp (by rw [← hdot, hz_quad])
  have hTz : T.toEuclideanLin z.val = 0 := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hkernel]
  change M.toEuclideanLin z.val = ((c : ℂ) • z.val)
  rw [hMzrel, hTz, zero_add]

end Xyeorexa.HermitianAlgebra
