import XyeorexaFormalization.BornBound
/-!
# From a finite state-exclusion dual matrix to a diagonal witness
The matrix acts on the ambient complex Euclidean space. Bounds are quadratic-form
bounds for all complex vectors, with no assumptions on the signs of eigenvalues.
-/
noncomputable section
open Matrix Set
open scoped ComplexOrder
namespace Xyeorexa
open Ellipsoid
variable {d : ℕ}

def DualMatrix (F : Set (Ray d)) (m : ℝ) (Y : Mat d) : Prop :=
  Y.IsHermitian ∧ m ≤ Y.trace.re ∧ ∀ x : UnitVec d, ray x ∈ F → ∀ u : Vec d,
    (inner ℂ u (Y.toEuclideanLin u)).re ≤ ‖inner ℂ x.val u‖^2

def FiniteSDP (n : ℕ) : Prop :=
  ∀ F : Set (Ray (n+2)), F.Finite → F.Nonempty → ∀ m ∈ Ioc (0:ℝ) 1,
    m ≤ commonMass F → ∃ Y, DualMatrix F m Y

theorem spectral_frame {Y : Mat d} (hY : Y.IsHermitian) (e : Equiv.Perm (Fin d)) :
    ∃ U : Frame d, ∀ v : Vec d,
    (inner ℂ (U.val v) (Y.toEuclideanLin (U.val v))).re =
      ∑ i, hY.eigenvalues (e.symm i) * ‖v i‖^2 := by
  let b := hY.eigenvectorBasis.reindex e
  let U := Unitary.linearIsometryEquiv.symm b.repr.symm
  refine ⟨U, ?_⟩
  intro v
  have hsym := isSymmetric_toEuclideanLin_iff.mpr hY
  have he (i : Fin d) : Y.toEuclideanLin (b i) = (hY.eigenvalues (e.symm i) : ℂ) • b i := by
    unfold b
    rw [OrthonormalBasis.reindex_apply]
    ext j
    change (Y *ᵥ (hY.eigenvectorBasis (e.symm i)).ofLp) j = _
    rw [hY.mulVec_eigenvectorBasis, Pi.smul_apply, Complex.real_smul]
    rfl
  have hv : b.repr (U.val v) = v := b.repr.apply_symm_apply v
  have hz (i : Fin d) : (b.repr (Y.toEuclideanLin (U.val v))) i =
      (hY.eigenvalues (e.symm i) : ℂ) * v i := by
    rw [b.repr_apply_apply, ← hsym, he, inner_smul_left, ← b.repr_apply_apply, hv]
    simp
  rw [← b.repr.inner_map_map, hv, PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz, RCLike.inner_apply, mul_assoc]
  change ((hY.eigenvalues (e.symm i) : ℂ) * (v i * star (v i))).re = _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem spectral_split {k : ℕ} (x : UnitVec (k+1)) (a : Fin (k+1) → ℝ)
    (h : ∀ v : Vec (k+1), ∑ i, a i * ‖v i‖^2 ≤ ‖inner ℂ x.val v‖^2) :
    Below x (a 0) (fun i => -a i.succ) := by
  intro t y
  let v : Vec (k+1) := WithLp.toLp 2 (Fin.cons t y)
  have h0 : v 0 = t := by simp [v]
  have hj (j : Fin k) : v j.succ = y j := by simp [v]
  have hp : inner ℂ x.val v = pairing x t y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct,
      Fin.sum_univ_succ, h0]
    simp only [Pi.star_apply, hj, pairing, Ellipsoid.tail]
  have hv := h v
  rw [Fin.sum_univ_succ, h0, hp] at hv
  simp only [hj] at hv
  simp only [penalty, neg_mul, Finset.sum_neg_distrib]
  linarith

theorem spectral_signs {k : ℕ} (x : UnitVec (k+1)) {L : ℝ} {s : Fin k → ℝ}
    (hL : 0 < L) (h : Below x L s) : L ≤ 1 ∧ ∀ i, 0 ≤ s i := by
  have hv : L ≤ ‖x.val 0‖^2 := by
    simpa [pairing, penalty] using h 1 0
  have hp : 0 < ‖x.val 0‖^2 := hL.trans_le hv
  refine ⟨hv.trans ?_, ?_⟩
  · have hh := norm_split x
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun i => ‖Ellipsoid.tail x i‖^2) (fun _ _ => sq_nonneg _)]
  intro j
  let y : Fin k → ℂ := Pi.single j (-star (x.val 0))
  have he : pairing x (star (Ellipsoid.tail x j)) y = 0 := by
    simp [pairing, y, Pi.single_apply, mul_comm]
  have hs : penalty s y = s j * ‖x.val 0‖^2 := by
    rw [penalty, Finset.sum_eq_single j]
    · simp [y]
    · intro i _ hij
      simp [y,hij]
    · simp
  have ht := h (star (Ellipsoid.tail x j)) y
  rw [hs, he, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add] at ht
  exact nonneg_of_mul_nonneg_left ((mul_nonneg hL.le (sq_nonneg _)).trans ht) hp

theorem positive_of_dual {k : ℕ} {F : Set (Ray (k+1))} (hne : F.Nonempty)
    {m : ℝ} (hm : 0 < m) {Y : Mat (k+1)} (hd : DualMatrix F m Y) : PositiveWitness F m := by
  obtain ⟨hY,htr,hform⟩ := hd
  rw [hY.trace_eq_sum_eigenvalues, Complex.re_sum] at htr
  change m ≤ ∑ j, hY.eigenvalues j at htr
  have hi : ∃ i, 0 < hY.eigenvalues i := by
    by_contra! hn
    exact (hm.trans_le htr).not_ge (Finset.sum_nonpos fun i _ => hn i)
  obtain ⟨i,hi⟩ := hi
  let e := Equiv.swap (0 : Fin (k+1)) i
  let a := fun j => hY.eigenvalues (e.symm j)
  let s := fun j : Fin k => -a j.succ
  have hL : 0 < a 0 := by simpa [a, e] using hi
  obtain ⟨U,hU⟩ := spectral_frame hY e
  have hh (x : UnitVec (k+1)) (hx : ray (act U x) ∈ F) : Below x (a 0) s := by
    apply spectral_split x a
    intro v
    have hv := hform _ hx (U.val v)
    change (inner ℂ (U.val v) (Y.toEuclideanLin (U.val v))).re ≤
      ‖inner ℂ (U.val x.val) (U.val v)‖^2 at hv
    rw [Unitary.inner_map_map, hU] at hv
    exact hv
  obtain ⟨q,hq⟩ := hne
  obtain ⟨x,rfl⟩ := ray_surjective q
  obtain ⟨h1,hs⟩ := spectral_signs _ hL (hh (act U⁻¹ x) (by rw [← act_mul,mul_inv_cancel]; exact hq))
  have ht : m ≤ ∑ j, a j := by rw [show ∑ j, a j = _ from e.symm.sum_comp hY.eigenvalues]; exact htr
  rw [Fin.sum_univ_succ] at ht
  have hb : ∑ j, s j ≤ a 0 - m := by
    unfold s
    rw [Finset.sum_neg_distrib]
    linarith
  exact ⟨U,a 0,s,⟨sub_nonneg.mp ((Finset.sum_nonneg (fun i _ => hs i)).trans hb),h1⟩,hs,hb,hh⟩

theorem finiteDual_of_sdp {n : ℕ} (hs : FiniteSDP n) : FiniteDual n := by
  intro F hf hne m hm hl
  obtain ⟨Y, hY⟩ := hs F hf hne m hm hl
  exact positive_of_dual hne hm.1 hY

end Xyeorexa
