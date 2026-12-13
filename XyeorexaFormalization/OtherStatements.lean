import XyeorexaFormalization.Statement
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Other claims in §§03, 05 and 07
Only definitions. No estimates, choice of an optimizer, or regularity assumptions enter.
The top-level predicates start in complex dimension two, except Rigidity which starts in three.
-/
noncomputable section
open Set MeasureTheory
open scoped ComplexOrder
namespace Xyeorexa

def rayCap {d : ℕ} (z : UnitVec d) (r : ℝ) : Set (Ray d) :=
  ray '' {x | 1 - r < ‖inner ℂ z.val x.val‖ ^ 2}

def closedRayCap {d : ℕ} (z : UnitVec d) (r : ℝ) : Set (Ray d) :=
  ray '' {x | 1 - r ≤ ‖inner ℂ z.val x.val‖ ^ 2}

def SharpPair (n : ℕ) : Prop :=
  ∀ z : UnitVec (n+2), ∀ r ∈ Icc (0:ℝ) 1,
    IsOpen (rayCap z r) ∧ IsOpen (rayCap z (1-r)) ∧
    ν n (rayCap z r ×ˢ rayCap z (1-r)) = 0 ∧
    (μ (n+2)).real (rayCap z r) = r^(n+1) ∧
    (μ (n+2)).real (rayCap z (1-r)) = (1-r)^(n+1)

/-- The interior equality assertion following the inequality, printed p. 8. -/
def Rigidity (j : ℕ) : Prop :=
  ∀ A B : Set (Ray (j+3)), NullMeasurableSet A (μ (j+3)) →
    NullMeasurableSet B (μ (j+3)) → ν (j+1) (A ×ˢ B) = 0 →
    (μ (j+3)).real A ∈ Ioo (0:ℝ) 1 → (μ (j+3)).real B ∈ Ioo (0:ℝ) 1 →
    (μ (j+3)).real A ^ (1/((j:ℝ)+2)) + (μ (j+3)).real B ^ (1/((j:ℝ)+2)) = 1 →
    ∃ z : UnitVec (j+3), ∃ r ∈ Ioo (0:ℝ) 1,
      A =ᵐ[μ (j+3)] rayCap z r ∧ B =ᵐ[μ (j+3)] rayCap z (1-r)

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def born {d : ℕ} (x : Ray d) (E : Mat d) : ℝ :=
  (Matrix.trace (E * Matrix.of x.val)).re

def isPOVM {d k : ℕ} (E : Fin k → Mat d) : Prop :=
  (∀ i, (E i).PosSemidef) ∧ ∑ i, E i = 1

def massValues {d : ℕ} (S : Set (Ray d)) : Set ℝ :=
  {a | ∃ k : ℕ, ∃ E : Fin k → Mat d, isPOVM E ∧
    a = ∑ i, sInf ((fun x => born x (E i)) '' S)}

def commonMass {d : ℕ} (S : Set (Ray d)) := sInf (massValues S)

def finitePositive {d : ℕ} (S : Set (Ray d)) : Prop :=
  ∀ F ⊆ S, F.Finite → F.Nonempty → 0 < commonMass F

def radiusSq (n : ℕ) (m : ℝ) :=
  ((Real.sqrt ((n:ℝ)+1-m) - Real.sqrt ((n:ℝ)*m)) / ((n:ℝ)+1))^2

/-- μ.real is defined on all sets via outer measure. -/
def FixedMass (n : ℕ) : Prop :=
  ∀ m ∈ Ioc (0:ℝ) 1,
    (∀ S : Set (Ray (n+2)), S.Nonempty → m ≤ commonMass S →
      (μ (n+2)).real S ≤ (radiusSq (n+1) m)^(n+1)) ∧
    ∀ z : UnitVec (n+2), let C := closedRayCap z (radiusSq (n+1) m)
    C.Nonempty ∧ commonMass C = m ∧ (μ (n+2)).real C = (radiusSq (n+1) m)^(n+1)

def FiniteEndpoint (n : ℕ) : Prop :=
  (∀ S : Set (Ray (n+2)), finitePositive S → (μ (n+2)).real S ≤ (1/((n:ℝ)+2))^(n+1)) ∧
  ∀ z : UnitVec (n+2), let C := rayCap z (1/((n:ℝ)+2))
  finitePositive C ∧ (μ (n+2)).real C = (1/((n:ℝ)+2))^(n+1)

def Theorem2 : Prop := ∀ n, FixedMass n ∧ FiniteEndpoint n
end Xyeorexa
