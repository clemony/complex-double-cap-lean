import XyeorexaFormalization.Ellipsoid
import XyeorexaFormalization.CapProbability
import XyeorexaFormalization.CellScalar

/-! From diagonal coordinate constraints to outer measure, including zero factors. -/
noncomputable section
open Set MeasureTheory
namespace Xyeorexa.Ellipsoid

/-- All unit representatives in the specified frame obey the diagonal inequality.
A zero individual volume factor forces the corresponding coordinate to vanish. -/
def Fits {k : ℕ} (S : Set (Ray (k+1))) (U : Frame (k+1)) (p : Fin k → ℝ) : Prop :=
  ∀ x : UnitVec (k+1), ray (act U x) ∈ S →
    x ∈ sectionSet p ∧ (∀ j, p j = 0 → x.val j.succ = 0)

theorem outer_of_closed {d : ℕ} [NeZero d] (S : Set (Ray d)) (U : Frame d)
    (K : Set (UnitVec d)) (hK : IsClosed K)
    (hsat : ∀ x y : UnitVec d, (∀ i, ‖x.val i‖ = ‖y.val i‖) → y ∈ K → x ∈ K)
    (hin : ∀ x, ray (act U x) ∈ S → x ∈ K) :
    (μ d).real S ≤ (σ d).real K := by
  let f := ray ∘ act U
  have hmp : MeasurePreserving f (σ d) (μ d) := (ray_preserving _).comp (σ_invariant U)
  have hcont : Continuous f :=
    ray_continuous.comp (act_continuous.comp (continuous_const.prodMk continuous_id))
  have hi : S ⊆ f '' K := by
    intro q hq
    obtain ⟨y, rfl⟩ := ray_surjective q
    have h : act U (act U⁻¹ y) = y := by rw [← act_mul, mul_inv_cancel]; rfl
    exact ⟨_, hin (act U⁻¹ y) (by rwa [h]), congrArg ray h⟩
  refine (measureReal_mono hi).trans ?_
  rw [← hmp.measureReal_preimage (hK.isCompact.image hcont).measurableSet.nullMeasurableSet]
  refine measureReal_mono ?_
  rintro x ⟨y,hy,he⟩
  obtain ⟨c, hc, hcy⟩ := (ray_eq_iff (act U x) (act U y)).mp he.symm
  have hx : x.val = c • y.val := by
    apply (Unitary.linearIsometryEquiv U).injective
    rw [map_smul]
    exact hcy
  refine hsat x y ?_ hy
  intro i
  rw [hx, PiLp.smul_apply, norm_smul, hc, one_mul]

theorem coordinate_zero {n : ℕ} (j : Fin (n+2)) :
    (σ (n+2)).real {x | x.val j = 0} = 0 := by
  let T := {x | 1 - (1:ℝ) < overlap (basisPoint j) x}
  have hm : MeasurableSet T := (isOpen_lt continuous_const (overlap_cont _)).measurableSet
  have ht : (σ (n+2)).real T = 1 := by
    unfold T
    rw [rotate_cap, cap_distribution n _ ⟨zero_le_one, le_rfl⟩, one_pow]
  have he : {x : UnitVec (n+2) | x.val j = 0} = Tᶜ := by
    ext x
    simp [T, overlap, basisPoint, EuclideanSpace.inner_single_left]
  rw [he]
  have heq := measureReal_add_measureReal_compl hm (μ := σ (n+2))
  rw [ht, probReal_univ] at heq
  linarith

theorem fits_bound {n : ℕ} (S : Set (Ray (n+2))) (U : Frame (n+2))
    (p : Fin (n+1) → ℝ) (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (hf : Fits S U p) :
    (μ (n+2)).real S ≤ ∏ j, p j := by
  by_cases hpos : ∀ j, 0 < p j
  · rw [← section_volume p (fun i => ⟨hpos i, (hp i).2⟩)]
    apply outer_of_closed S U _ _ _ (fun x hx => (hf x hx).1)
    · unfold sectionSet energy
      exact isClosed_le (by fun_prop) continuous_const
    · intro x y hxy hy
      simpa only [sectionSet, mem_ofPred_eq, energy, hxy] using
        (show energy p (fun j => y.val j.succ) ≤ 1 from hy)
  · push Not at hpos
    obtain ⟨j,hj⟩ := hpos
    have he := le_antisymm hj (hp j).1
    rw [Finset.prod_eq_zero (Finset.mem_univ j) he, ← coordinate_zero j.succ]
    refine outer_of_closed S U _ (isClosed_eq (by fun_prop) continuous_const) ?_
      (fun x hx => (hf x hx).2 j he)
    intro x y hxy hy
    change x.val j.succ = 0
    change y.val j.succ = 0 at hy
    apply norm_eq_zero.mp
    rw [hxy, hy, norm_zero]

theorem fixed_mass_geometry {n : ℕ} (S : Set (Ray (n+2))) (U : Frame (n+2))
    (s : Fin (n+1) → ℝ) {m L : ℝ} (hm : m ∈ Ioc (0:ℝ) 1) (hL : L ∈ Icc m 1)
    (hs : ∀ j, 0 ≤ s j) (hsum : ∑ j, s j ≤ L-m)
    (hf : Fits S U (fun j => (1-L)*s j / (s j + L))) :
    (μ (n+2)).real S ≤ (radiusSq (n+1) m)^(n+1) := by
  have hp := hm.1.trans_le hL.1
  refine (fits_bound S U _ ?_ hf).trans (Cell.full_product_bound (Nat.succ_pos n) s
    hm.1.le hm.2 hL.1 hL.2 hp hs hsum)
  intro i
  have hn := hs i
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hL.2) hn) (by positivity),
    (div_le_one (by positivity : 0 < s i + L)).mpr (by nlinarith)⟩

theorem finite_positive_geometry {n : ℕ} (S : Set (Ray (n+2))) (U : Frame (n+2))
    (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 ≤ r i) (hsum : ∑ i, r i ≤ 1)
    (hf : Fits S U (fun i => r i / (1 + r i))) :
    (μ (n+2)).real S ≤ (1/((n:ℝ)+2))^(n+1) := by
  have he := Cell.normalized_endpoint_product (Nat.succ_pos n) r hr hsum
  rw [Nat.cast_succ, add_assoc, one_add_one_eq_two, ← one_div] at he
  refine (fits_bound S U _ ?_ hf).trans he
  intro i
  have hi := hr i
  exact ⟨by positivity, (div_le_one (by positivity : 0 < 1 + r i)).mpr (by linarith)⟩

end Xyeorexa.Ellipsoid
