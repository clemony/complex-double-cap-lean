import XyeorexaFormalization.Statement

/-!
Direct dimension parameters and a separate formula for the incidence event.
The second statement spells out the supremum in Montina, Conjecture 2, p. 2.
No deformation, variation or optimizer is imported.
-/
noncomputable section
open MeasureTheory Set Xyeorexa
namespace DoubleCapSpec

def twoSets : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    letI : NeZero d := ⟨by omega⟩
    ∀ A B : Set (Ray d), NullMeasurableSet A (μ d) → NullMeasurableSet B (μ d) →
      haar d {U | ray (act U (basisPoint ⟨0,by omega⟩)) ∈ A ∧
                  ray (act U (basisPoint ⟨1,by omega⟩)) ∈ B} = 0 →
      (μ d).real A ^ (1 / ((d:ℝ) - 1)) + (μ d).real B ^ (1 / ((d:ℝ) - 1)) ≤ 1

def sphere : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ z : UnitVec N,
    let C := {x : UnitVec N | (1:ℝ)/2 < ‖inner ℂ z.val x.val‖^2}
    let volumes := {a : ℝ | ∃ S : Set (UnitVec N), NullMeasurableSet S (σ N) ∧
      (∀ x ∈ S, ∀ y ∈ S, inner ℂ x.val y.val ≠ 0) ∧ (σ N).real S = a}
    IsOpen C ∧ (∀ x ∈ C, ∀ y ∈ C, inner ℂ x.val y.val ≠ 0) ∧
    sSup volumes = (σ N).real C ∧ (σ N).real C = (1/2 : ℝ) ^ (N-1)

end DoubleCapSpec
