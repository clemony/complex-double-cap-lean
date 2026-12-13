import XyeorexaFormalization.DoubleCapSpec
import XyeorexaFormalization.Attainment

/-! Comparison to the unshifted specification, including the raw Haar event. -/
noncomputable section
open MeasureTheory Set
namespace Xyeorexa

theorem haar_event {n : ℕ} {A B : Set (Ray (n+2))}
    (ha : NullMeasurableSet A (μ (n+2))) (hb : NullMeasurableSet B (μ (n+2))) :
    haar (n+2) {U | ray (act U (basisPoint ⟨0,by omega⟩)) ∈ A ∧
                         ray (act U (basisPoint ⟨1,by omega⟩)) ∈ B} = ν n (A ×ˢ B) := by
  have ht : NullMeasurableSet (A ×ˢ B) (ν n) :=
    (ha.preimage (fst_law n).quasiMeasurePreserving).inter
      (hb.preimage (snd_law n).quasiMeasurePreserving)
  rw [← (pair_law n).measure_preimage ht]
  have he : (⟨1,by omega⟩ : Fin (n+2)) = 1 := by ext; simp
  rw [he]
  rfl

theorem double_cap_comparison : Theorem3 ↔ DoubleCapSpec.twoSets := by
  have he (n : ℕ) : ((n+2 : ℕ):ℝ) - 1 = (n:ℝ)+1 := by push_cast; ring
  constructor
  · intro h d hd
    obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2, by omega⟩
    intro A B ha hb hz
    rw [he]
    exact h n A B ha hb ((haar_event ha hb).symm.trans hz)
  · intro h n A B ha hb hz
    simpa only [he] using h (n+2) (by omega) A B ha hb ((haar_event ha hb).trans hz)

theorem half_cap_area (k : ℕ) : (σ (k+1)).real (cap k (1/2)) = (1/2:ℝ)^k := by
  cases k with
  | zero =>
    have he : cap 0 (1/2) = univ := by
      refine eq_univ_of_forall fun x => ?_
      have h := unit_norm x
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at h
      change 1-(1:ℝ)/2 < ‖x.val 0‖ ^ 2
      rw [h]
      norm_num
    rw [he]
    simp
  | succ k => exact cap_distribution k _ ⟨by norm_num, by norm_num⟩

theorem sphere_comparison (h : MontinaConjecture) : DoubleCapSpec.sphere := by
  intro N hn
  obtain ⟨k,rfl⟩ : ∃ k, N = k+1 := ⟨N-1, by omega⟩
  intro z
  have he : (σ (k+1)).real {x | (1:ℝ)/2 < overlap z x} = (1/2:ℝ)^k := by
    have ht := rotate_cap z (1/2)
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, half_cap_area] at ht
    exact ht
  refine ⟨isOpen_lt continuous_const (overlap_cont z), ?_, ?_, he⟩
  · intro x hx y hy ho
    change (1:ℝ)/2 < overlap z x at hx
    change (1:ℝ)/2 < overlap z y at hy
    linarith [overlap_pair z x y ho]
  · exact (h k).csSup_eq.trans he.symm

end Xyeorexa
