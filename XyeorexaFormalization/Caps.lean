import XyeorexaFormalization.OtherStatements
import XyeorexaFormalization.Montina
/-! The quotient topology, arbitrary axes, and incidence of complementary open caps. -/
noncomputable section
open Set MeasureTheory
namespace Xyeorexa
variable {d : ℕ}

theorem quotient_ray : Topology.IsQuotientMap (@ray d) :=
  .of_surjective_continuous ray_surjective ray_continuous

def overlap (z x : UnitVec d) : ℝ := ‖inner ℂ z.val x.val‖ ^ 2

theorem overlap_cont (z : UnitVec d) : Continuous (overlap z) :=
  (continuous_const.inner continuous_subtype_val).norm.pow _

theorem overlap_le (z x : UnitVec d) : overlap z x ≤ 1 := by
  exact pow_le_one₀ (norm_nonneg _) (by simpa using norm_inner_le_norm (𝕜 := ℂ) z.val x.val)

theorem overlap_phase {x y : UnitVec d} (z : UnitVec d) (h : ray x = ray y) :
    overlap z x = overlap z y := by
  obtain ⟨c, hc, hx⟩ := (ray_eq_iff x y).mp h
  simp only [overlap, hx, inner_smul_right, norm_mul, hc, one_mul]

theorem preimage_rayCap (z : UnitVec d) (r : ℝ) :
    ray ⁻¹' rayCap z r = {x | 1-r < overlap z x} := by
  refine Set.Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro x ⟨y, hy, he⟩
  change 1-r < overlap z x
  rw [← overlap_phase z he]
  exact hy

theorem rayCap_open (z : UnitVec d) (r : ℝ) : IsOpen (rayCap z r) := by
  rw [← quotient_ray.isOpen_preimage, preimage_rayCap]
  exact isOpen_lt continuous_const (overlap_cont z)

theorem overlap_coordinate {k : ℕ} (U : Frame (k+1)) (x : UnitVec (k+1)) :
    overlap (act U (basisPoint 0)) (act U x) = ‖x.val 0‖ ^ 2 := by
  change ‖inner ℂ (U.val (basisPoint 0).val) (U.val x.val)‖ ^ 2 = _
  rw [Unitary.inner_map_map]
  simp [basisPoint, EuclideanSpace.inner_single_left]

theorem rotate_cap {k : ℕ} (z : UnitVec (k+1)) (r : ℝ) :
    (σ (k+1)).real {x | 1-r < overlap z x} = (σ (k+1)).real (cap k r) := by
  obtain ⟨U, hU⟩ := frame_sends 0 z
  rw [← (σ_invariant U).measureReal_preimage
    (isOpen_lt continuous_const (overlap_cont z)).measurableSet.nullMeasurableSet, ← hU]
  simp only [Set.preimage_ofPred_eq, overlap_coordinate, cap]

theorem rayCap_measure {k : ℕ} (z : UnitVec (k+1)) (r : ℝ) :
    (μ (k+1)).real (rayCap z r) = (σ (k+1)).real (cap k r) := by
  rw [← (ray_preserving _).measureReal_preimage (rayCap_open z r).measurableSet.nullMeasurableSet,
    preimage_rayCap, rotate_cap]

theorem overlap_pair (z x y : UnitVec d) (h : inner ℂ x.val y.val = 0) :
    overlap z x + overlap z y ≤ 1 := by
  let v := fun b : Bool => if b then y.val else x.val
  have hf : inner ℂ y.val x.val = 0 := by rw [← inner_conj_symm, h, map_zero]
  have ho : Orthonormal ℂ v := by
    refine ⟨by intro i; cases i <;> simp [v], ?_⟩
    intro i j hij
    cases i <;> cases j <;> simp_all [v]
  have hh := ho.sum_inner_products_le (s := Finset.univ) z.val
  simpa [Fintype.sum_bool, v, overlap, norm_inner_symm, add_comm] using hh

theorem cap_pair_zero {n : ℕ} (z : UnitVec (n+2)) (r : ℝ) :
    ν n (rayCap z r ×ˢ rayCap z (1-r)) = 0 := by
  rw [ν, Measure.map_apply (pair_continuous n).measurable
    ((rayCap_open _ _).prod (rayCap_open _ _)).measurableSet]
  apply measure_mono_null (t := ∅) _ measure_empty
  rintro U ⟨hx, hy⟩
  change act U (basisPoint 0) ∈ ray ⁻¹' rayCap z r at hx
  change act U (basisPoint 1) ∈ ray ⁻¹' rayCap z (1-r) at hy
  rw [preimage_rayCap] at hx hy
  simp only [mem_ofPred_eq] at hx hy
  have h := overlap_pair z _ _ (act_ortho U (show (0 : Fin (n+2)) ≠ 1 by exact zero_ne_one))
  exfalso
  linarith

end Xyeorexa
