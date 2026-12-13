import XyeorexaFormalization.Theorem2
/-!
The dual maximum in §03, p. 4. This supplementary result includes zero mass.
The sharp volume proof only uses the positive-mass implication.
-/
noncomputable section
open Matrix Set MeasureTheory
open scoped ComplexOrder MatrixOrder
namespace Xyeorexa
variable {d : ℕ}

def dualTraces (F : Set (Ray d)) : Set ℝ :=
  {m | ∃ Y : Mat d, Y.IsHermitian ∧ (∀ q ∈ F, (Matrix.of q.val - Y).PosSemidef) ∧
    Y.trace.re = m}

theorem trace_test {D : Mat d} (hd : D.IsHermitian) :
    D.PosSemidef ↔ ∀ X : Mat d, X.PosSemidef → 0 ≤ (D * X).trace.re := by
  constructor
  · intro h X hX
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
    rw [hB, Matrix.star_eq_conjTranspose, ← mul_assoc, Matrix.trace_mul_cycle]
    exact (Complex.nonneg_iff.mp (h.mul_mul_conjTranspose_same B).trace_nonneg).1
  · intro h
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hd, fun u => ?_⟩
    let X := vecMulVec u (star u)
    have hx : X.PosSemidef := posSemidef_vecMulVec_self_star u
    have he : (D * X).trace = star u ⬝ᵥ (D *ᵥ u) := by
      unfold X
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    have hs : star (D * X).trace = (D * X).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hx.1.eq, hd.eq, trace_mul_comm]
    have hi := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at hi
    rw [← he]
    exact Complex.nonneg_iff.mpr ⟨h X hx, by linarith⟩

theorem weak_dual {F : Set (Ray d)} (hne : F.Nonempty) {m : ℝ} (hm : m ∈ dualTraces F) :
    m ≤ commonMass F := by
  obtain ⟨Y,_,hy,rfl⟩ := hm
  apply le_csInf (Cell.massValues_nonempty F hne)
  rintro _ ⟨k,E,hE,rfl⟩
  have he (i : Fin k) : (Y * E i).trace.re ≤ sInf ((fun q => born q (E i)) '' F) := by
    apply le_csInf (hne.image _)
    rintro _ ⟨q,hq,rfl⟩
    have ht := (trace_test (hy q hq).1).mp (hy q hq) _ (hE.1 i)
    rw [sub_mul, trace_sub, Complex.sub_re, trace_mul_comm (Matrix.of q.val)] at ht
    exact sub_nonneg.mp ht
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ => he i))
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, hE.2, mul_one]

/-- The infimum over actual finite POVMs is the largest feasible Hermitian trace. -/
theorem finite_dual_max [NeZero d] {F : Set (Ray d)} (hf : F.Finite) (hne : F.Nonempty) :
    IsGreatest (dualTraces F) (commonMass F) := by
  obtain ⟨L,hL,hp⟩ := Exclusion.finite_functional hf hne (Cell.commonMass_nonneg F hne) le_rfl
  let M := functionalRepresenter L
  let Y := Exclusion.symPart M
  have hY : Y.IsHermitian := Exclusion.symPart_hermitian M
  have ht (X : Mat d) (hx : X.IsHermitian) : (Y * X).trace.re = L X :=
    (functionalRepresenter_hermitian_pairing M X hx).trans (functionalRepresenter_trace L X).symm
  refine ⟨⟨Y,hY,?_, ?_⟩, fun _ h => weak_dual hne h⟩
  · intro q hq
    have hqH : (Matrix.of q.val).IsHermitian := by
      obtain ⟨x,rfl⟩ := ray_surjective q
      exact (posSemidef_vecMulVec_self_star x.val.ofLp).isHermitian
    apply (trace_test (hqH.sub hY)).mpr
    intro X hx
    rw [sub_mul, trace_sub, Complex.sub_re, ht X hx.1, trace_mul_comm (Matrix.of q.val)]
    exact sub_nonneg.mpr (hp q hq X hx)
  · simpa using (ht 1 isHermitian_one).trans hL

/-- The critical cap has zero common mass despite strict positivity on every
nonempty finite subset. -/
theorem critical_mass_zero {n : ℕ} (z : UnitVec (n+2)) :
    commonMass (rayCap z (1/((n:ℝ)+2))) = 0 := by
  let C := rayCap z (1/((n:ℝ)+2))
  have hv : (μ (n+2)).real C = (1/((n:ℝ)+2))^(n+1) := ((finite_endpoint n).2 z).2
  have hn : C.Nonempty := by
    by_contra! h
    rw [h] at hv
    simp only [measureReal_empty] at hv
    exact (by positivity : 0 < (1/((n:ℝ)+2))^(n+1)).ne hv
  refine le_antisymm ?_ (Cell.commonMass_nonneg C hn)
  by_contra! h
  have hm : commonMass C ∈ Ioc (0:ℝ) 1 := ⟨h,mass_le_one C hn⟩
  have hu := ((fixed_mass n) _ hm).1 C hn le_rfl
  have hlt := radius_strict (n+1) ⟨le_rfl,zero_le_one⟩ ⟨hm.1.le,hm.2⟩ hm.1
  have hz : radiusSq (n+1) 0 = 1/((n:ℝ)+2) := by
    change Cell.scalarProfile (n+1) 0 = _
    rw [Cell.scalarProfile_zero, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, one_div]
  rw [hv, ← hz] at hu
  exact (pow_lt_pow_left₀ hlt (radius_range (n+1) hm).1 (Nat.succ_ne_zero n)).not_ge hu

end Xyeorexa
