import XyeorexaFormalization.ExclusionCone

/-!
# Finite state exclusion, via M. Riesz extension
Extend (aI,r) ↦ r - a m from the two-dimensional subspace of scalar totals.
The restriction to (X,0), with sign reversed, is the required lower functional.
-/
noncomputable section
open Matrix Set
open scoped ComplexOrder
namespace Xyeorexa.Exclusion
variable {d k : ℕ} [NeZero d]

def plane (d : ℕ) : Submodule ℝ (Mat d × ℝ) :=
  (Submodule.span ℝ ({1} : Set (Mat d))).prod ⊤

omit [NeZero d] in
theorem plane_mem (a r : ℝ) : (a • (1 : Mat d), r) ∈ plane d :=
  ⟨Submodule.mem_span_singleton.mpr ⟨a,rfl⟩, trivial⟩

def lower (d : ℕ) [NeZero d] (m : ℝ) : (Mat d × ℝ) →ₗ[ℝ] ℝ where
  toFun v := v.2 - (v.1 0 0).re * m
  map_add' := by
    intro v w
    simp only [Prod.snd_add, Prod.fst_add, Matrix.add_apply, Complex.add_re]
    ring
  map_smul' := by
    intro r v
    simp only [Prod.smul_snd, Prod.smul_fst, Matrix.smul_apply, Complex.smul_re,
      RingHom.id_apply, smul_eq_mul]
    ring

theorem lower_nonneg {F : Set (Ray d)} (hne : F.Nonempty) (p : Fin k → Ray d)
    (hp : ∀ i, p i ∈ F) {m : ℝ} (hm : 0 ≤ m) (h : m ≤ commonMass F) :
    ∀ x : plane d, x.val ∈ cone p → 0 ≤ lower d m x.val := by
  rintro ⟨⟨X,r⟩,hX⟩ ⟨E,hE,hx,hc⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hX.1
  change a • (1 : Mat d) = X at ha
  subst X
  change ∑ i, E i = symPart (a • (1 : Mat d)) at hx
  rw [symPart_one] at hx
  have hle : a*m ≤ r := (cost_lower hne p hp hm h E hE hx).trans hc
  simpa [lower, Matrix.smul_apply, Complex.smul_re] using sub_nonneg.mpr hle

omit [NeZero d] in
theorem cofinal (p : Fin k → Ray d) (j : Fin k) (y : Mat d × ℝ) :
    ∃ x : plane d, x.val + y ∈ cone p := by
  obtain ⟨a,ha⟩ := shift y.1
  obtain ⟨E,hE,hx,hc⟩ := one_outcome p j _ ha
  refine ⟨⟨(a • 1, cost p E - y.2), plane_mem _ _⟩, E,hE,?_,?_⟩
  · change _ = symPart (a • (1 : Mat d) + y.1)
    rw [symPart_add, symPart_one,hx]
  · change cost p E ≤ cost p E - y.2 + y.2
    rw [sub_add_cancel]

theorem extend {F : Set (Ray d)} (hne : F.Nonempty) (p : Fin k → Ray d)
    (j : Fin k) (hp : ∀ i, p i ∈ F) {m : ℝ} (hm : 0 ≤ m) (h : m ≤ commonMass F) :
    ∃ L : Mat d →ₗ[ℝ] ℝ, L 1 = m ∧ ∀ i, ∀ X : Mat d, X.PosSemidef → L X ≤ born (p i) X := by
  let f := (lower d m).toPMap (plane d)
  obtain ⟨g,he,hg⟩ := riesz_extension (cone p) f (lower_nonneg hne p hp hm h) (cofinal p j)
  have hplane (a r : ℝ) : g (a • (1 : Mat d),r) = r - a*m := by
    have ht : g (a • (1 : Mat d),r) = lower d m (a • (1 : Mat d),r) :=
      he ⟨_, plane_mem a r⟩
    simpa [lower, Matrix.smul_apply, Complex.smul_re] using ht
  refine ⟨-(g.comp (LinearMap.inl ℝ (Mat d) ℝ)),?_,?_⟩
  · change -g (1,0) = m
    simpa using congrArg Neg.neg (hplane 1 0)
  · intro i X hx
    obtain ⟨E,hE,hx',hc⟩ := one_outcome p i X hx
    have hv : (X,born (p i) X) ∈ cone p := by
      refine ⟨E,hE,?_,hc.le⟩
      exact hx'.trans (symPart_fixed hx.1).symm
    have hz := hg _ hv
    have h0 (t : ℝ) : g (0,t) = t := by simpa using hplane 0 t
    rw [show (X,born (p i) X) = (X,(0:ℝ)) + (0,born (p i) X) by simp, map_add, h0] at hz
    change -g (X,0) ≤ born (p i) X
    linarith

theorem finite_functional {F : Set (Ray d)} (hf : F.Finite) (hne : F.Nonempty)
    {m : ℝ} (hm : 0 ≤ m) (h : m ≤ commonMass F) :
    ∃ L : Mat d →ₗ[ℝ] ℝ, L 1 = m ∧
      ∀ q ∈ F, ∀ X : Mat d, X.PosSemidef → L X ≤ born q X := by
  let := hf.to_subtype
  obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin ↥F
  obtain ⟨q,hq⟩ := hne
  let p : Fin k → Ray d := fun i => (e.symm i).val
  obtain ⟨L,hL,hp⟩ := extend ⟨q,hq⟩ p (e ⟨q,hq⟩) (fun i => (e.symm i).property) hm h
  refine ⟨L,hL,?_⟩
  intro z hz X hx
  simpa [p] using hp (e ⟨z,hz⟩) X hx

omit [NeZero d] in
theorem born_rank_one (x : UnitVec d) (u : Vec d) :
    born (ray x) (vecMulVec u.ofLp (star u.ofLp)) = ‖inner ℂ x.val u‖^2 := by
  rw [Cell.born_ray_eq_quadratic, vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
  rw [op_smul_eq_smul]
  rw [dotProduct_smul, smul_eq_mul, Matrix.star_dotProduct u.ofLp x.val.ofLp, mul_comm,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
    dotProduct_comm]

end Xyeorexa.Exclusion
