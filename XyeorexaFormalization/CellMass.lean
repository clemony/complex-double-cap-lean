import XyeorexaFormalization.OtherStatements
import XyeorexaFormalization.Rays
import Mathlib.Tactic
import Mathlib.Data.Matrix.Mul

noncomputable section
open Set
open scoped ComplexOrder Matrix
namespace Xyeorexa.Cell

open Xyeorexa

/-- The trace against a ray projector is the corresponding quadratic form. -/
lemma born_ray_eq_quadratic {d : ℕ} (u : UnitVec d) (E : Mat d) :
    born (ray u) E = (star u.val ⬝ᵥ (E *ᵥ u.val)).re := by
  simp [born, ray, projector, Matrix.trace, Matrix.mul_apply, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_comm]

/-- Every positive effect has nonnegative Born score on every ray. -/
lemma born_nonneg_of_posSemidef {d : ℕ} (E : Mat d) (hE : E.PosSemidef) (x : Ray d) :
    0 ≤ born x E := by
  obtain ⟨u, rfl⟩ := ray_surjective x
  rw [born_ray_eq_quadratic]
  exact (Complex.nonneg_iff.mp (hE.dotProduct_mulVec_nonneg u.val)).1

/-- Every effect-score set is nonempty and bounded below when the ray set is nonempty. -/
lemma born_image_nonempty_bddBelow {d : ℕ} (S : Set (Ray d)) (hS : S.Nonempty)
    (E : Mat d) (hE : E.PosSemidef) :
    ((fun x => born x E) '' S).Nonempty ∧ BddBelow ((fun x => born x E) '' S) := by
  refine ⟨?_, ⟨0, ?_⟩⟩
  · rcases hS with ⟨x, hx⟩
    exact ⟨born x E, ⟨x, hx, rfl⟩⟩
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact born_nonneg_of_posSemidef E hE x

/-- Lower bounds pass through the infimum of each score set. -/
lemma born_score_sInf_nonneg {d : ℕ} (S : Set (Ray d)) (hS : S.Nonempty)
    (E : Mat d) (hE : E.PosSemidef) :
    0 ≤ sInf ((fun x => born x E) '' S) := by
  obtain ⟨hne, hbdd⟩ := born_image_nonempty_bddBelow S hS E hE
  apply le_csInf hne
  rintro y ⟨x, hx, rfl⟩
  exact born_nonneg_of_posSemidef E hE x

/-- All POVM values are nonnegative, so the outer infimum has an explicit lower bound. -/
lemma massValues_nonneg {d : ℕ} (S : Set (Ray d)) (hS : S.Nonempty) :
    ∀ a ∈ massValues S, 0 ≤ a := by
  intro a ha
  rcases ha with ⟨k, E, hE, rfl⟩
  exact Finset.sum_nonneg fun i hi => born_score_sInf_nonneg S hS (E i) (hE.1 i)

/-- The single-outcome identity POVM witnesses that the value set is nonempty. -/
lemma massValues_nonempty {d : ℕ} (S : Set (Ray d)) (_hS : S.Nonempty) :
    (massValues S).Nonempty := by
  refine ⟨∑ i : Fin 1, sInf ((fun x => born x (1 : Mat d)) '' S), ?_⟩
  refine ⟨1, fun _ => (1 : Mat d), ?_, rfl⟩
  change (∀ i : Fin 1, (1 : Mat d).PosSemidef) ∧
    (∑ i : Fin 1, (1 : Mat d)) = 1
  constructor
  · intro i
    exact Matrix.PosSemidef.one
  · simp

/-- The common mass is therefore an ordinary nonnegative real infimum. -/
lemma commonMass_nonneg {d : ℕ} (S : Set (Ray d)) (hS : S.Nonempty) :
    0 ≤ commonMass S := by
  apply le_csInf (massValues_nonempty S hS)
  exact massValues_nonneg S hS

/-- Finite subcollection mass values, including the required nonemptiness condition. -/
def finiteMassValues {d : ℕ} (S : Set (Ray d)) : Set ℝ :=
  {a | ∃ F : Set (Ray d), F ⊆ S ∧ F.Finite ∧ F.Nonempty ∧ a = commonMass F}

/-- The finite-subcollection infimum is nonempty for nonempty `S`. -/
lemma finiteMassValues_nonempty {d : ℕ} (S : Set (Ray d)) (hS : S.Nonempty) :
    (finiteMassValues S).Nonempty := by
  rcases hS with ⟨x, hx⟩
  refine ⟨commonMass {x}, {x}, ?_⟩
  refine ⟨Set.singleton_subset_iff.mpr hx, Set.finite_singleton x, ⟨x, rfl⟩, rfl⟩

/-- Every finite-subcollection mass is nonnegative, giving a lower bound for its infimum. -/
lemma finiteMassValues_nonneg {d : ℕ} (S : Set (Ray d)) (_hS : S.Nonempty) :
    ∀ a ∈ finiteMassValues S, 0 ≤ a := by
  intro a ha
  rcases ha with ⟨F, hFS, hFfin, hFne, rfl⟩
  exact commonMass_nonneg F hFne

/-- The finite-subcollection mass values are bounded below. -/
lemma finiteMassValues_bddBelow {d : ℕ} (S : Set (Ray d)) (hS : S.Nonempty) :
    BddBelow (finiteMassValues S) := ⟨0, finiteMassValues_nonneg S hS⟩

/-- The scalar cost of one chosen POVM on a ray set. -/
def povmValue {d k : ℕ} (S : Set (Ray d)) (E : Fin k → Mat d) : ℝ :=
  ∑ i, sInf ((fun x => born x (E i)) '' S)

/-- Every POVM value is one of the values whose infimum defines common mass. -/
lemma povmValue_mem_massValues {d k : ℕ} (S : Set (Ray d)) (E : Fin k → Mat d)
    (hE : isPOVM E) : povmValue S E ∈ massValues S := by
  exact ⟨k, E, hE, rfl⟩

/-- Every common mass lies below the value of any fixed POVM. -/
lemma commonMass_le_povmValue {d k : ℕ} (S : Set (Ray d)) (hS : S.Nonempty)
    (E : Fin k → Mat d) (hE : isPOVM E) : commonMass S ≤ povmValue S E := by
  apply csInf_le (⟨0, massValues_nonneg S hS⟩ : BddBelow (massValues S))
  exact povmValue_mem_massValues S E hE

/-- A POVM cannot have zero outcomes in positive matrix dimension. -/
lemma isPOVM_outcomes_pos {d k : ℕ} (hd : 0 < d) (E : Fin k → Mat d)
    (hE : isPOVM E) : 0 < k := by
  by_contra hk
  have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
  subst k
  have hsum : (0 : Mat d) = 1 := by simpa using hE.2
  have hdiag := congrFun (congrFun hsum ⟨0, hd⟩) ⟨0, hd⟩
  norm_num at hdiag

/-- Enlarging a ray set can only lower each score infimum, and hence its common mass. -/
lemma commonMass_anti_mono {d : ℕ} {F S : Set (Ray d)} (hFS : F ⊆ S)
    (hF : F.Nonempty) (hS : S.Nonempty) : commonMass S ≤ commonMass F := by
  apply le_csInf (massValues_nonempty F hF)
  intro b hb
  rcases hb with ⟨k, E, hE, rfl⟩
  have hterm : ∀ i : Fin k,
      sInf ((fun x => born x (E i)) '' S) ≤ sInf ((fun x => born x (E i)) '' F) := by
    intro i
    have hSimage := born_image_nonempty_bddBelow S hS (E i) (hE.1 i)
    have hFimage := born_image_nonempty_bddBelow F hF (E i) (hE.1 i)
    apply le_csInf hFimage.1
    intro y hy
    exact csInf_le hSimage.2 (Set.image_mono hFS hy)
  have hval : povmValue S E ≤ povmValue F E := by
    exact Finset.sum_le_sum (fun i hi => hterm i)
  exact (commonMass_le_povmValue S hS E hE).trans hval

/-- A finite list of near-minimizers for one POVM gives a finite subset with nearly the same
common-mass upper bound. -/
lemma finiteMassValues_sInf_le_povmValue {d k : ℕ} (hd : 0 < d)
    (S : Set (Ray d)) (hS : S.Nonempty) (E : Fin k → Mat d) (hE : isPOVM E) :
    sInf (finiteMassValues S) ≤ povmValue S E := by
  by_contra hnot
  have hgap : povmValue S E < sInf (finiteMassValues S) := lt_of_not_ge hnot
  let ε : ℝ := (sInf (finiteMassValues S) - povmValue S E) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hk : 0 < k := isPOVM_outcomes_pos hd E hE
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let δ : ℝ := ε / (k : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; exact div_pos hε hkR
  have hnear : ∀ i : Fin k, ∃ x ∈ S,
      born x (E i) < sInf ((fun y => born y (E i)) '' S) + δ := by
    intro i
    have himage := born_image_nonempty_bddBelow S hS (E i) (hE.1 i)
    have hInfLt : sInf ((fun y => born y (E i)) '' S) <
        sInf ((fun y => born y (E i)) '' S) + δ := lt_add_of_pos_right _ hδ
    obtain ⟨y, hy, hyl⟩ := exists_lt_of_csInf_lt (s := (fun y => born y (E i)) '' S)
      himage.1 hInfLt
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x, hx, hyl⟩
  choose x hxS hxs using hnear
  let F : Set (Ray d) := Set.range x
  have hFsub : F ⊆ S := by
    rintro y ⟨i, rfl⟩
    exact hxS i
  have hFfin : F.Finite := Set.finite_range x
  have hFnon : F.Nonempty := ⟨x ⟨0, hk⟩, ⟨⟨0, hk⟩, rfl⟩⟩
  have hterm : ∀ i : Fin k,
      sInf ((fun y => born y (E i)) '' F) ≤ born (x i) (E i) := by
    intro i
    apply csInf_le ⟨0, ?_⟩
    · exact ⟨x i, ⟨i, rfl⟩, rfl⟩
    · intro y hy
      rcases hy with ⟨z, hz, rfl⟩
      exact born_nonneg_of_posSemidef (E i) (hE.1 i) z
  have hFvalue : povmValue F E ≤ ∑ i : Fin k, born (x i) (E i) :=
    Finset.sum_le_sum (fun i hi => hterm i)
  have hsumStrict :
      (∑ i : Fin k, born (x i) (E i)) <
        ∑ i : Fin k, (sInf ((fun y => born y (E i)) '' S) + δ) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact (hxs i).le
    · exact ⟨⟨0, hk⟩, Finset.mem_univ _, hxs ⟨0, hk⟩⟩
  have hsumNear :
      (∑ i : Fin k, born (x i) (E i)) < povmValue S E + ε := by
    have hsumEq :
        ∑ i : Fin k, (sInf ((fun y => born y (E i)) '' S) + δ) =
          povmValue S E + ε := by
      simp [povmValue, δ, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp [hkR.ne']
    rw [← hsumEq]
    exact hsumStrict
  have hfinle : sInf (finiteMassValues S) ≤ commonMass F := by
    apply csInf_le (finiteMassValues_bddBelow S hS)
    exact ⟨F, hFsub, hFfin, hFnon, rfl⟩
  have hcommonle : commonMass F ≤ povmValue F E := commonMass_le_povmValue F hFnon E hE
  have hbound : sInf (finiteMassValues S) < povmValue S E + ε :=
    lt_of_le_of_lt (hfinle.trans (hcommonle.trans hFvalue)) hsumNear
  dsimp [ε] at hbound
  linarith

/-- The common mass of a nonempty ray set is the infimum of the common masses of its finite
nonempty subsets. The proof only uses finite outcome POVMs and bounded-below Born scores. -/
theorem commonMass_eq_sInf_finiteMassValues {d : ℕ} (hd : 0 < d)
    (S : Set (Ray d)) (hS : S.Nonempty) :
    commonMass S = sInf (finiteMassValues S) := by
  apply le_antisymm
  · apply le_csInf (finiteMassValues_nonempty S hS)
    intro a ha
    rcases ha with ⟨F, hFS, hFfin, hFne, rfl⟩
    exact commonMass_anti_mono hFS hFne hS
  · apply le_csInf (massValues_nonempty S hS)
    intro a ha
    rcases ha with ⟨k, E, hE, rfl⟩
    exact finiteMassValues_sInf_le_povmValue hd S hS E hE

/-- Expanded statement of the finite approximation theorem. -/
theorem commonMass_eq_sInf_finite_subsets {d : ℕ} (hd : 0 < d)
    (S : Set (Ray d)) (hS : S.Nonempty) :
    commonMass S = sInf {a | ∃ F : Set (Ray d), F ⊆ S ∧ F.Finite ∧ F.Nonempty ∧
      a = commonMass F} := by
  simpa [finiteMassValues] using commonMass_eq_sInf_finiteMassValues hd S hS

/-- The form used by Theorem 2, in complex dimension `n+2`. -/
theorem commonMass_eq_sInf_finite_subsets_nPlusTwo {n : ℕ}
    (S : Set (Ray (n + 2))) (hS : S.Nonempty) :
    commonMass S = sInf {a | ∃ F : Set (Ray (n + 2)), F ⊆ S ∧ F.Finite ∧ F.Nonempty ∧
      a = commonMass F} := by
  apply commonMass_eq_sInf_finite_subsets (d := n + 2) (by omega) S hS

end Xyeorexa.Cell
end
