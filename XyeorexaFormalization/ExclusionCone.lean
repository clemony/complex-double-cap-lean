import XyeorexaFormalization.Spectral
import Mathlib.Analysis.Convex.Cone.Extension
/-!
# State exclusion as a positive extension problem
The cone consists of pairs (X,c) with a positive decomposition of the Hermitian
part of X of assigned cost at most c. Using the Hermitian part allows extension
on the full real vector space of complex matrices.
-/
noncomputable section
open Matrix Set
open scoped ComplexOrder MatrixOrder
namespace Xyeorexa.Exclusion
open Cell
variable {d k : ℕ}

def symPart (X : Mat d) : Mat d := (1/2:ℝ) • (X + Xᴴ)

theorem symPart_hermitian (X : Mat d) : (symPart X).IsHermitian := by
  unfold IsHermitian symPart
  rw [conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

theorem symPart_fixed {X : Mat d} (hx : X.IsHermitian) : symPart X = X := by
  rw [symPart, hx.eq]
  module

theorem symPart_smul (a : ℝ) (X : Mat d) : symPart (a • X) = a • symPart X := by
  unfold symPart
  rw [conjTranspose_smul, star_trivial, ← smul_add, smul_comm]

theorem symPart_add (X Y : Mat d) : symPart (X + Y) = symPart X + symPart Y := by
  unfold symPart
  rw [conjTranspose_add]
  module

theorem symPart_one (a : ℝ) : symPart (a • (1 : Mat d)) = a • (1 : Mat d) := by
  rw [symPart_smul, symPart_fixed isHermitian_one]

theorem born_smul (q : Ray d) (a : ℝ) (X : Mat d) : born q (a • X) = a * born q X := by
  rw [born, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul, born]

theorem born_add (q : Ray d) (X Y : Mat d) : born q (X+Y) = born q X + born q Y := by
  simp only [born, Matrix.add_mul, trace_add, Complex.add_re]

def cost (p : Fin k → Ray d) (E : Fin k → Mat d) := ∑ i, born (p i) (E i)

theorem one_outcome (p : Fin k → Ray d) (j : Fin k) (X : Mat d) (hx : X.PosSemidef) :
    ∃ E : Fin k → Mat d, (∀ i, (E i).PosSemidef) ∧ ∑ i, E i = X ∧ cost p E = born (p j) X := by
  let E : Fin k → Mat d := fun i => if i = j then X else 0
  refine ⟨E, ?_, ?_, ?_⟩
  · intro i
    unfold E
    split
    · exact hx
    · exact PosSemidef.zero
  · simp [E]
  · rw [cost, Finset.sum_eq_single j]
    · simp [E]
    · intro i _ h
      simp [E,h,born]
    · simp

def cone (p : Fin k → Ray d) : PointedCone ℝ (Mat d × ℝ) where
  carrier := {v | ∃ E : Fin k → Mat d, (∀ i, (E i).PosSemidef) ∧
    ∑ i, E i = symPart v.1 ∧ cost p E ≤ v.2}
  zero_mem' := by
    exact ⟨fun _ => 0, fun _ => PosSemidef.zero, by simp [symPart], by simp [cost,born]⟩
  add_mem' := by
    rintro x y ⟨E,hE,hX,hc⟩ ⟨F,hF,hY,hr⟩
    refine ⟨fun i => E i + F i, fun i => (hE i).add (hF i), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, hX,hY, Prod.fst_add, symPart_add]
    · simpa only [cost, born_add, Finset.sum_add_distrib, Prod.snd_add] using add_le_add hc hr
  smul_mem' := by
    rintro ⟨a,ha⟩ v ⟨E,hE,hX,hc⟩
    change 0 ≤ a at ha
    refine ⟨fun i => a • E i, fun i => (hE i).smul ha, ?_, ?_⟩
    · change _ = symPart (a • v.1)
      rw [← Finset.smul_sum, hX, symPart_smul]
    · change _ ≤ a * v.2
      simpa only [cost, born_smul, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left hc ha

theorem cost_lower {F : Set (Ray d)} (hne : F.Nonempty) (p : Fin k → Ray d)
    (hp : ∀ i, p i ∈ F) {m : ℝ} (hm : 0 ≤ m) (h : m ≤ commonMass F)
    (E : Fin k → Mat d) (hE : ∀ i, (E i).PosSemidef) {a : ℝ}
    (ha : ∑ i, E i = a • (1 : Mat d)) : a*m ≤ cost p E := by
  by_cases ht : 0 < a
  · let D := fun i => a⁻¹ • E i
    have hd : isPOVM D := by
      refine ⟨fun i => (hE i).smul (inv_pos.mpr ht).le, ?_⟩
      unfold D
      rw [← Finset.smul_sum, ha, inv_smul_smul₀ ht.ne']
    have hl : m ≤ cost p D := by
      refine (h.trans (commonMass_le_povmValue F hne D hd)).trans ?_
      exact Finset.sum_le_sum fun i _ => csInf_le
        (born_image_nonempty_bddBelow F hne _ (hd.1 i)).2 ⟨p i,hp i,rfl⟩
    simp only [cost, D, born_smul, ← Finset.mul_sum] at hl
    exact (le_inv_mul_iff₀ ht).mp hl
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht) hm).trans
      (Finset.sum_nonneg fun i _ => born_nonneg_of_posSemidef _ (hE i) _)

set_option maxHeartbeats 600000 in
open scoped Matrix.Norms.L2Operator in
theorem shift (X : Mat d) : ∃ r : ℝ, (r • (1 : Mat d) + symPart X).PosSemidef := by
  have hs := (symPart_hermitian X).isSelfAdjoint
  have hh := IsSelfAdjoint.le_algebraMap_norm_self _ hs.neg
  rw [Algebra.algebraMap_eq_smul_one] at hh
  refine ⟨‖-symPart X‖, ?_⟩
  rw [← nonneg_iff_posSemidef, ← sub_neg_eq_add, sub_nonneg]
  exact hh

end Xyeorexa.Exclusion
