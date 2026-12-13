import XyeorexaFormalization.Statement
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
Xyeoréxa 1.2, §02 p. 3 and Theorem 2 on pp. 4–5 (printed numbering).
Only the ambient sphere, ray and law come from the shared model. The measurement
score, infima, cap conditions, radius and both extrema are restated here.
-/
noncomputable section
open Xyeorexa Set MeasureTheory
open scoped ComplexOrder
namespace VolumeSpec

def mass {d : ℕ} (S : Set (Ray d)) : ℝ :=
  sInf {p : ℝ | ∃ k : ℕ, ∃ E : Fin k → Matrix (Fin d) (Fin d) ℂ,
    ((∀ i, (E i).PosSemidef) ∧ ∑ i, E i = 1) ∧
    p = ∑ i, sInf ((fun q => (Matrix.trace (E i * Matrix.of q.val)).re) '' S)}

def positiveOnFinite {d : ℕ} (S : Set (Ray d)) :=
  ∀ F ⊆ S, F.Finite → F.Nonempty → 0 < mass F

def v (n : ℕ) (m : ℝ) : ℝ :=
  ((Real.sqrt ((n:ℝ)+1-m) - Real.sqrt ((n:ℝ)*m)) / ((n:ℝ)+1))^2

/-- The manuscript's exponent n is k+1, so the dimension is k+2. -/
def fixed (k : ℕ) : Prop :=
  ∀ m ∈ Ioc (0:ℝ) 1,
    (∀ S : Set (Ray (k+2)), S.Nonempty → m ≤ mass S →
      (μ (k+2)).real S ≤ v (k+1) m ^ (k+1)) ∧
    ∀ z : UnitVec (k+2),
      let C := ray '' {x | 1 - v (k+1) m ≤ ‖inner ℂ z.val x.val‖^2}
      C.Nonempty ∧ mass C = m ∧ (μ (k+2)).real C = v (k+1) m ^ (k+1)

def endpoint (k : ℕ) : Prop :=
  (∀ S : Set (Ray (k+2)), positiveOnFinite S →
    (μ (k+2)).real S ≤ (1/((k:ℝ)+2))^(k+1)) ∧
  ∀ z : UnitVec (k+2),
    let C := ray '' {x | 1 - 1/((k:ℝ)+2) < ‖inner ℂ z.val x.val‖^2}
    positiveOnFinite C ∧ (μ (k+2)).real C = (1/((k:ℝ)+2))^(k+1)

def target := ∀ k, fixed k ∧ endpoint k
end VolumeSpec
