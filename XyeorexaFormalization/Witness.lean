import XyeorexaFormalization.Schur
/-!
# Two diagonal witness theorems
The only extra premise in each bound is a common quadratic witness in a
unitary frame, with the corresponding spectral budget. No measurability of S.
-/
noncomputable section
open Set MeasureTheory
namespace Xyeorexa.Ellipsoid
variable {k : ℕ}

theorem norm_split (x : UnitVec (k+1)) :
    ‖x.val 0‖^2 + ∑ j, ‖tail x j‖^2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x.val
  rw [unit_norm, one_pow, Fin.sum_univ_succ] at h
  exact h.symm

theorem normalize_endpoint (x : UnitVec (k+1)) (s : Fin k → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hc : Compressed x s) :
    x ∈ sectionSet (fun i => s i/(1+s i)) ∧
      ∀ i, s i/(1+s i) = 0 → x.val i.succ = 0 := by
  constructor
  · have he : energy (fun i => s i/(1+s i)) (tail x) =
        energy s (tail x) + ∑ i, ‖tail x i‖^2 := by
      unfold energy
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : s i = 0
      · simp [h, compressed_zero hc h]
      · have hn : 0 < 1 + s i := by linarith [hs i]
        field_simp
    change energy _ (tail x) ≤ 1
    rw [he]
    exact (add_le_add_left (compressed_schur hc) _).trans_eq (norm_split x)
  · intro i hi
    have hn : 0 < 1 + s i := by linarith [hs i]
    exact compressed_zero hc ((div_eq_zero_iff.mp hi).resolve_right hn.ne')

theorem normalize_below (x : UnitVec (k+1)) {L : ℝ} (s : Fin k → ℝ)
    (hL : L ∈ Ioc (0:ℝ) 1) (hs : ∀ i, 0 ≤ s i) (hc : Below x L s) :
    x ∈ sectionSet (fun i => (1-L)*s i/(s i+L)) ∧
      ∀ i, (1-L)*s i/(s i+L) = 0 → x.val i.succ = 0 := by
  have hL0 := hL.1
  have hq := below_schur hs hc
  have hsum := norm_split x
  rcases hL.2.eq_or_lt with h|h
  · subst L
    have hn : 0 ≤ energy s (tail x) :=
      Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hs i)
    have ht (i : Fin k) : tail x i = 0 := by
      have hb := Finset.single_le_sum (f := fun i => ‖tail x i‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg (tail x i)]
    refine ⟨?_, fun i _ => ht i⟩
    simp [sectionSet, energy]
  have he : (1-L) * energy (fun i => (1-L)*s i/(s i+L)) (tail x) =
      (∑ i, ‖tail x i‖^2) + L * energy s (tail x) := by
    unfold energy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : s i = 0
    · simp [hi, below_zero hL0 hc hi]
    · have hs' : 0 < s i + L := by linarith [hs i]
      have h' := sub_pos.mpr h
      field_simp
  constructor
  · change energy _ (tail x) ≤ 1
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    rw [he]
    linarith
  · intro i hi
    have hs' : 0 < s i + L := by linarith [hs i]
    have hp := (div_eq_zero_iff.mp hi).resolve_right hs'.ne'
    exact below_zero hL0 hc ((mul_eq_zero.mp hp).resolve_left (sub_pos.mpr h).ne')

def PositiveWitness {k : ℕ} (S : Set (Ray (k+1))) (m : ℝ) : Prop :=
  ∃ (U : Frame (k+1)) (L : ℝ) (s : Fin k → ℝ),
    L ∈ Icc m 1 ∧ (∀ i, 0 ≤ s i) ∧ (∑ i, s i ≤ L-m) ∧
    ∀ x : UnitVec (k+1), ray (act U x) ∈ S → Below x L s

def EndpointWitness {k : ℕ} (S : Set (Ray (k+1))) : Prop :=
  ∃ (U : Frame (k+1)) (s : Fin k → ℝ), (∀ i, 0 ≤ s i) ∧ (∑ i, s i ≤ 1) ∧
    ∀ x : UnitVec (k+1), ray (act U x) ∈ S → Compressed x s

theorem volume_of_positive {n : ℕ} {S : Set (Ray (n+2))} {m : ℝ}
    (hm : m ∈ Ioc (0:ℝ) 1) (hw : PositiveWitness S m) :
    (μ (n+2)).real S ≤ (radiusSq (n+1) m)^(n+1) := by
  obtain ⟨U,L,s,hL,hs,hb,h⟩ := hw
  exact fixed_mass_geometry S U s hm hL hs hb (fun x hx =>
    normalize_below x s ⟨hm.1.trans_le hL.1,hL.2⟩ hs (h x hx))

theorem volume_of_endpoint {n : ℕ} {S : Set (Ray (n+2))} (hw : EndpointWitness S) :
    (μ (n+2)).real S ≤ (1/((n:ℝ)+2))^(n+1) := by
  obtain ⟨U,s,hs,hb,h⟩ := hw
  exact finite_positive_geometry S U s hs hb (fun x hx => normalize_endpoint x s hs (h x hx))

end Xyeorexa.Ellipsoid
