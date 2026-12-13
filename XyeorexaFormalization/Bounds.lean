import XyeorexaFormalization.Montina
/-! Unconditional all-dimensional consequences of one full Haar frame. -/
noncomputable section
open Set MeasureTheory Metric
namespace Xyeorexa

theorem any_pair_law {n : ℕ} (i j : Fin (n+2)) (h : i ≠ j) :
    MeasurePreserving (fun U => (column i U, column j U)) (haar (n+2)) (ν n) := by
  let f : Bool → Fin (n+2) := fun t => if t then 1 else 0
  let g : Bool → Fin (n+2) := fun t => if t then j else i
  have hf : Function.Injective f := by
    intro a b e
    cases a <;> cases b <;> simp_all [f]
  have hg : Function.Injective g := by
    intro a b e
    cases a <;> cases b <;> simp_all [g, Ne.symm h]
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have h0 : e 0 = i := he false
  have h1 : e 1 = j := he true
  obtain ⟨V, hv⟩ := frame_permute e
  have hV : MeasurePreserving (· * V) (haar (n+2)) (haar (n+2)) :=
    ⟨(continuous_mul_const V).measurable, right_invariance V⟩
  have heq : (fun U => (column i U, column j U)) = pair n ∘ (· * V) := by
    ext U <;> simp [pair, column, act_mul, hv, h0, h1]
  rw [heq]
  exact (pair_law n).comp hV

/-- Pairwise a.e. exclusion on a frame of d columns gives d·μ(A) ≤ 1.
This bound is weaker than the conjecture when d > 2. -/
theorem frame_bound {n : ℕ} (A : Set (Ray (n+2))) (hA : NullMeasurableSet A (μ (n+2)))
    (hz : ν n (A ×ˢ A) = 0) : ((n:ℝ)+2) * (μ (n+2)).real A ≤ 1 := by
  let F := fun i : Fin (n+2) => column i ⁻¹' A
  have hd : (↑(Finset.univ : Finset (Fin (n+2))) : Set (Fin (n+2))).Pairwise
      (Function.onFun (AEDisjoint (haar (n+2))) F) := by
    intro i _ j _ hij
    exact (any_pair_law i j hij).quasiMeasurePreserving.preimage_null hz
  have hm (i : Fin (n+2)) (_ : i ∈ Finset.univ) : NullMeasurableSet (F i) (haar (n+2)) :=
    hA.preimage (column_law i).quasiMeasurePreserving
  have hF (i : Fin (n+2)) : (haar (n+2)).real (F i) = (μ (n+2)).real A :=
    congrArg ENNReal.toReal ((column_law i).measure_preimage hA)
  have hu : (haar (n+2)).real (⋃ i ∈ Finset.univ, F i) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq (by simp)
  rw [measureReal_biUnion_finset₀ hd hm] at hu
  simpa [hF] using hu

theorem sphere_frame_bound {n : ℕ} (S : Set (UnitVec (n+2)))
    (hs : NullMeasurableSet S (σ (n+2))) (ha : Avoids S) :
    (σ (n+2)).real S ≤ 1 / ((n:ℝ)+2) := by
  refine compact_test hs (by positivity) fun K hK hc => (compact_image_area hc).trans ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact frame_bound _ (hc.image ray_continuous).measurableSet.nullMeasurableSet
    (no_incidence hc hc (fun x hx y hy => ha x (hK hx) y (hK hy)))

end Xyeorexa
