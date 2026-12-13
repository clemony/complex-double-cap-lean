import XyeorexaFormalization.Orders
import XyeorexaFormalization.ObjectiveForm

/-! Recover a first derivative by polarizing the paired second derivative and contracting. -/
noncomputable section
open Matrix Asymptotics Filter
open scoped Matrix.Norms.Elementwise Topology
namespace Xyeorexa.HermitianAlgebra
variable {E ι : Type*} [NormedAddCommGroup E] [Fintype ι] [DecidableEq ι] {m : ℕ}

private theorem polar_test (Q : Matrix ι ι ℂ) (i j : ι) (hs : Q i j = Q j i) :
    (2:ℂ)⁻¹ * (testForm (Pi.single i 1 + Pi.single j 1) Q - testForm (Pi.single i 1) Q -
      testForm (Pi.single j 1) Q) = Q i j := by
  simp [testForm_apply, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib,
    apply_ite Complex.ofReal, ite_mul, mul_ite, hs]
  ring

private theorem functional_order {Q : E → Matrix ι ι ℂ}
    (hs : ∀ x i j, Q x i j = Q x j i) (hq : ∀ u, Vanish m (fun x => testForm u (Q x)))
    (L : Matrix ι ι ℂ →L[ℂ] ℂ) : Vanish m (fun x => L (Q x)) := by
  have he (i j : ι) : Vanish m (fun x => Q x i j) := by
    have h := ((hq (Pi.single i 1 + Pi.single j 1)).sub
      (hq (Pi.single i 1))).sub (hq (Pi.single j 1))
    exact (h.const_mul_left (2:ℂ)⁻¹).congr (fun x => polar_test _ _ _ (hs x i j)) (fun _ => rfl)
  have h : Vanish m (∑ i, ∑ j, fun x => L (single i j 1) * Q x i j) := by
    exact IsBigO.sum (fun i _ => IsBigO.sum (fun j _ => (he i j).const_mul_left _))
  refine h.congr (fun x => ?_) (fun _ => rfl)
  conv_rhs => rw [matrix_eq_sum_single (Q x)]
  simp only [Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

variable {d n : ℕ}
private theorem first_trace [NeZero d] (A : Set (Xyeorexa.Ray d)) (u : GenIndex d → ℝ) :
    tracePair (direction u) (grad A) = (firstMass A (direction u) : ℂ) := by
  change tr (direction u * grad A) = _
  rw [← direction_trace]
  exact firstCoord_eval A u

theorem firstMass_vanish (c : ℝ) (hc : c ≠ 0) (hn : 0 < n)
    (A B : E → Set (Ray (n+2)))
    (h₁ : ∀ u, Vanish m (fun x => c * firstMass (A x) (direction u) -
      firstMass (B x) (direction u)))
    (h₂ : ∀ u, Vanish m (fun x => c * secondMass (A x) (direction u) +
      secondMass (B x) (direction u))) :
    ∀ u, Vanish m (fun x => firstMass (A x) (direction u)) := by
  let F := explicitFrame (n+2)
  let Q := fun x => (c:ℂ) • hess F (A x) + hess F (B x)
  have hs (x : E) (i j : GenIndex (n+2)) : Q x i j = Q x j i := by
    simp only [Q, F, Matrix.add_apply, Matrix.smul_apply, hess_symm (A x) i j, hess_symm (B x) i j]
  have hq (v : GenIndex (n+2) → ℝ) : Vanish m (fun x => testForm v (Q x)) := by
    refine ((Complex.ofRealCLM.isBigO_comp _ _).trans (h₂ v)).congr (fun x => ?_) (fun _ => rfl)
    simp only [Q, F, map_add, map_smul, hess_eval, smul_eq_mul, secondMass,
      Complex.ofRealCLM_apply, Complex.ofReal_mul]
  intro u
  let L := (tracePair (direction u)).comp (contraction F)
  have hp := functional_order hs hq L
  have hplus : Vanish m (fun x => c * firstMass (A x) (direction u) +
      firstMass (B x) (direction u)) := by
    have hr := (Complex.reCLM.isBigO_comp _ _).trans (hp.const_mul_left (-(n:ℂ))⁻¹)
    refine hr.congr (fun x => ?_) (fun _ => rfl)
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [L, Q, F, ContinuousLinearMap.comp_apply, map_add, map_smul,
      explicit_integral, first_trace, smul_eq_mul, Complex.reCLM_apply]
    push_cast
    rw [show (-(n:ℂ))⁻¹ * ((c:ℂ) * (-((n:ℂ)+2-2) * (firstMass (A x) (direction u) : ℂ)) +
      -((n:ℂ)+2-2) * (firstMass (B x) (direction u) : ℂ)) =
      (c:ℂ) * (firstMass (A x) (direction u) : ℂ) + (firstMass (B x) (direction u) : ℂ) by
        field_simp; ring]
    simp
  refine ((hplus.add (h₁ u)).const_mul_left (2*c)⁻¹).congr (fun x => ?_) (fun _ => rfl)
  field_simp
  ring

end Xyeorexa.HermitianAlgebra
