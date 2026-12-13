import XyeorexaFormalization.Witness
/-! Compactness of the normalized and positive-trace families of witnesses. -/
noncomputable section
open Set MeasureTheory
namespace Xyeorexa.Ellipsoid
variable {k : ℕ}

/-- Solve the orthogonality constraint in homogeneous form before taking limits. -/
def transverse (x : UnitVec (k+1)) (y : Fin k → ℂ) := ∑ j, star (tail x j) * y j

theorem compressed_iff (x : UnitVec (k+1)) (s : Fin k → ℝ) :
    Compressed x s ↔ ∀ y, ‖transverse x y‖^2 ≤ ‖x.val 0‖^2 * penalty s y := by
  constructor
  · intro h y
    let z := star (x.val 0)
    have hz : pairing x (-transverse x y) (z • y) = 0 := by
      unfold pairing transverse
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (star _) z, ← Finset.mul_sum]
      unfold z
      ring
    have hp : penalty s (z • y) = ‖x.val 0‖^2 * penalty s y := by
      unfold penalty
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.smul_apply, norm_smul, z, norm_star]
      ring
    simpa only [hp, norm_neg] using h _ _ hz
  · intro h t y he
    have h0 : x.val 0 ≠ 0 := by
      intro hx
      have ht (i : Fin k) : tail x i = 0 := by
        have hh := h (Pi.single i 1)
        simp [transverse, hx, Pi.single_apply] at hh
        exact hh
      have hs := norm_split x
      simp [hx, ht] at hs
    change star (x.val 0) * t + transverse x y = 0 at he
    have hh := h y
    rw [show transverse x y = -(star (x.val 0)*t) by linear_combination he,
      norm_neg, norm_mul, norm_star, mul_pow] at hh
    exact le_of_mul_le_mul_left hh (sq_pos_of_pos (norm_pos_iff.mpr h0))

theorem compressed_of_below {x : UnitVec (k+1)} {s : Fin k → ℝ} {L : ℝ}
    (hL : 0 < L) (h : Below x L s) : Compressed x (fun i => s i / L) := by
  intro t y he
  have hv := h t y
  rw [he, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add] at hv
  have hp : penalty (fun i => s i / L) y = penalty s y / L := by
    simp only [penalty, Finset.sum_div, div_mul_eq_mul_div]
  rw [hp, le_div_iff₀ hL, mul_comm]
  exact hv

theorem endpoint_of_positive {S : Set (Ray (k+1))} {m : ℝ} (hm : 0 < m)
    (hw : PositiveWitness S m) : EndpointWitness S := by
  obtain ⟨U,L,s,hL,hs,hb,h⟩ := hw
  have hp := hm.trans_le hL.1
  refine ⟨U,fun i => s i / L,fun i => div_nonneg (hs i) hp.le,?_,
    fun x hx => compressed_of_below hp (h x hx)⟩
  rw [← Finset.sum_div, div_le_one hp]
  exact hb.trans (sub_le_self _ hm.le)

abbrev Params (k : ℕ) := Frame (k+1) × ℝ × (Fin k → ℝ)

def budget (k : ℕ) (m : ℝ) : Set (Params k) :=
  {p | p.2.1 ∈ Icc m 1 ∧ (∀ i, 0 ≤ p.2.2 i) ∧ ∑ i, p.2.2 i ≤ p.2.1 - m}

theorem budget_compact (k : ℕ) {m : ℝ} (hm : 0 ≤ m) : IsCompact (budget k m) := by
  have he : budget k m =
      (univ ×ˢ (Icc m 1 ×ˢ Icc (0 : Fin k → ℝ) 1)) ∩
        {p : Params k | ∑ i, p.2.2 i ≤ p.2.1 - m} := by
    ext p
    constructor
    · rintro ⟨hL,hs,hb⟩
      refine ⟨⟨trivial, hL, hs, ?_⟩,hb⟩
      intro i
      exact (Finset.single_le_sum (f := p.2.2) (fun j _ => hs j) (Finset.mem_univ i)).trans
        (hb.trans ((sub_le_self _ hm).trans hL.2))
    · rintro ⟨⟨_,hL,hs,_⟩,hb⟩
      exact ⟨hL,hs,hb⟩
  rw [he]
  exact (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_le (by fun_prop) (by fun_prop))

def supports (D : UnitVec (k+1) → ℝ → (Fin k → ℝ) → Prop)
    (S : Set (Ray (k+1))) (p : Params k) :=
  ∀ x, ray (act p.1 x) ∈ S → D x p.2.1 p.2.2

theorem compact_supports {S : Set (Ray (k+1))} (hs : S.Nonempty)
    {m : ℝ} (hm : 0 ≤ m) (D : UnitVec (k+1) → ℝ → (Fin k → ℝ) → Prop)
    (hd : ∀ x, IsClosed {p : Params k | D (act p.1⁻¹ x) p.2.1 p.2.2})
    (hf : ∀ F ⊆ S, F.Finite → F.Nonempty → ∃ p ∈ budget k m, supports D F p) :
    ∃ p ∈ budget k m, supports D S p := by
  classical
  let t := fun x : ↥(ray ⁻¹' S) => {p : Params k | D (act p.1⁻¹ x.val) p.2.1 p.2.2}
  have hfin (u : Finset ↥(ray ⁻¹' S)) : (budget k m ∩ ⋂ i ∈ u, t i).Nonempty := by
    obtain ⟨q,hq⟩ := hs
    let f := fun x : ↥(ray ⁻¹' S) => ray x.val
    let F := insert q (f '' (u : Set ↥(ray ⁻¹' S)))
    have hF : F ⊆ S := by
      rintro x (h|⟨y,_,rfl⟩)
      · exact h ▸ hq
      · exact y.property
    obtain ⟨p,hp,hsup⟩ := hf F hF ((u.finite_toSet.image f).insert q) (insert_nonempty _ _)
    refine ⟨p,hp,mem_iInter₂.mpr ?_⟩
    intro i hi
    apply hsup
    rw [← act_mul, mul_inv_cancel]
    exact mem_insert_of_mem _ ⟨i,hi,rfl⟩
  obtain ⟨p,hp,hall⟩ := (budget_compact k hm).inter_iInter_nonempty t (fun i => hd i.val) hfin
  refine ⟨p,hp,?_⟩
  intro x hx
  have hx' := mem_iInter.mp hall (⟨act p.1 x,hx⟩ : ↥(ray ⁻¹' S))
  change D (act p.1⁻¹ (act p.1 x)) p.2.1 p.2.2 at hx'
  rw [← act_mul, inv_mul_cancel] at hx'
  exact hx'

set_option synthInstance.maxHeartbeats 80000 in
theorem invAction_cont (x : UnitVec (k+1)) :
    Continuous (fun p : Params k => act p.1⁻¹ x) := by
  have hU : Continuous (fun U : Frame (k+1) => (U⁻¹ : Frame (k+1))) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.star
  exact (act_continuous.comp ((hU.comp continuous_fst).prodMk continuous_const))

set_option synthInstance.maxHeartbeats 80000 in
theorem compact_positive {S : Set (Ray (k+1))} (hs : S.Nonempty) {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ F ⊆ S, F.Finite → F.Nonempty → PositiveWitness F m) : PositiveWitness S m := by
  have hd (x : UnitVec (k+1)) :
      IsClosed {p : Params k | Below (act p.1⁻¹ x) p.2.1 p.2.2} := by
    have hc := invAction_cont x
    unfold Below
    simp only [ofPred_forall]
    refine isClosed_iInter fun t => isClosed_iInter fun y => ?_
    unfold pairing tail penalty
    exact isClosed_le (by fun_prop) (by fun_prop)
  have he (F) (hF : F ⊆ S) (hfin : F.Finite) (hne : F.Nonempty) :
      ∃ p ∈ budget k m, supports Below F p := by
    obtain ⟨U,L,s,hL,hp,hb,h⟩ := hf F hF hfin hne
    exact ⟨(U,L,s), ⟨hL,hp,hb⟩,h⟩
  obtain ⟨⟨U,L,s⟩,⟨hL,hp,hb⟩,h⟩ := compact_supports hs hm Below hd he
  exact ⟨U,L,s,hL,hp,hb,h⟩

set_option synthInstance.maxHeartbeats 80000 in
theorem compact_endpoint {S : Set (Ray (k+1))} (hs : S.Nonempty)
    (hf : ∀ F ⊆ S, F.Finite → F.Nonempty → EndpointWitness F) : EndpointWitness S := by
  let D := fun (x : UnitVec (k+1)) (_ : ℝ) (s : Fin k → ℝ) => Compressed x s
  have hd (x : UnitVec (k+1)) :
      IsClosed {p : Params k | D (act p.1⁻¹ x) p.2.1 p.2.2} := by
    have hc := invAction_cont x
    simp only [D, compressed_iff, ofPred_forall]
    refine isClosed_iInter fun y => ?_
    unfold transverse tail penalty
    exact isClosed_le (by fun_prop) (by fun_prop)
  have he (F) (hF : F ⊆ S) (hfin : F.Finite) (hne : F.Nonempty) :
      ∃ p ∈ budget k 0, supports D F p := by
    obtain ⟨U,s,hp,hb,h⟩ := hf F hF hfin hne
    exact ⟨(U,1,s), ⟨⟨zero_le_one,le_rfl⟩,hp,by simpa using hb⟩,h⟩
  obtain ⟨p,⟨hL,hp,hb⟩,h⟩ := compact_supports hs le_rfl D hd he
  exact ⟨p.1,p.2.2,hp,hb.trans ((sub_zero _).le.trans hL.2),h⟩

/-- Existence of a diagonalized finite witness. This interface separates the finite SDP and its spectral reduction
from the compact intersection proof. -/
def FiniteDual (n : ℕ) : Prop :=
  ∀ F : Set (Ray (n+2)), F.Finite → F.Nonempty → ∀ m ∈ Ioc (0:ℝ) 1,
    m ≤ commonMass F → PositiveWitness F m

theorem finite_bound_of_dual {n : ℕ} (hd : FiniteDual n)
    (S : Set (Ray (n+2))) (hs : finitePositive S) :
    (μ (n+2)).real S ≤ (1/((n:ℝ)+2))^(n+1) := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h, measureReal_empty]
    positivity
  apply volume_of_endpoint
  apply compact_endpoint h
  intro F hF hf hne
  have hp := hs F hF hf hne
  have hm : 0 < min (commonMass F) 1 := lt_min hp zero_lt_one
  exact endpoint_of_positive hm (hd F hf hne _ ⟨hm, min_le_right _ _⟩ (min_le_left _ _))

end Xyeorexa.Ellipsoid
