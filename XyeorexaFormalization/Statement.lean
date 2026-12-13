/- Unitary adaptation informed by LeanShadow, OrthogonalHaar, Apache-2.0.
   See third_party/LeanShadow for attribution and changes. -/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Independent specifications

No proof module is imported. The dimension of the two-set problem is n + 2.
The Montina statement includes the separate ambient dimension 1.
-/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace Xyeorexa

abbrev Vec (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev UnitVec (d : ℕ) := ↥(sphere (0 : Vec d) 1)

/-- Surface area divided by its total mass, on the actual complex unit sphere. -/
def σ (d : ℕ) : Measure (UnitVec d) :=
  let S := (volume : Measure (Vec d)).toSphere
  (S univ)⁻¹ • S

def projector {d : ℕ} (x : UnitVec d) : Fin d → Fin d → ℂ :=
  fun i j => x.val i * star (x.val j)

/-- A concrete model for CP^(d-1), with the subspace Borel structure. -/
abbrev Ray (d : ℕ) := ↥(range (@projector d))

def ray {d : ℕ} (x : UnitVec d) : Ray d := ⟨projector x, x, rfl⟩

def μ (d : ℕ) : Measure (Ray d) := (σ d).map ray

abbrev Frame (d : ℕ) := unitary (Vec d →L[ℂ] Vec d)

instance frameMeas (d : ℕ) : MeasurableSpace (Frame d) := borel _
instance frameBorel (d : ℕ) : BorelSpace (Frame d) := ⟨rfl⟩

instance frameStar (d : ℕ) : ContinuousStar (Vec d →L[ℂ] Vec d) :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

instance frameCompact (d : ℕ) [NeZero d] : CompactSpace (Frame d) := by
  let : ProperSpace (Vec d →L[ℂ] Vec d) := FiniteDimensional.proper ℂ _
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_iff_isClosed_bounded).mpr
  exact ⟨isClosed_unitary, isBounded_iff_forall_norm_le.mpr
    ⟨1, fun _ h => (CStarRing.norm_of_mem_unitary h).le⟩⟩

def haar (d : ℕ) [NeZero d] : Measure (Frame d) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Frame d))

def basisPoint {d : ℕ} (i : Fin d) : UnitVec d :=
  ⟨EuclideanSpace.single i 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

def act {d : ℕ} (U : Frame d) (x : UnitVec d) : UnitVec d :=
  ⟨U.val x.val, mem_sphere_zero_iff_norm.mpr
    ((Unitary.norm_map U _).trans (mem_sphere_zero_iff_norm.mp x.property))⟩

def column {d : ℕ} (i : Fin d) (U : Frame d) : Ray d := ray (act U (basisPoint i))

/-- One Haar draw, two different columns. Not a product of independent rays. -/
def pair (n : ℕ) (U : Frame (n+2)) : Ray (n+2) × Ray (n+2) :=
  (column 0 U, column 1 U)

def ν (n : ℕ) : Measure (Ray (n+2) × Ray (n+2)) := (haar (n+2)).map (pair n)

def TwoSet (n : ℕ) : Prop :=
  ∀ A B : Set (Ray (n+2)), NullMeasurableSet A (μ (n+2)) →
    NullMeasurableSet B (μ (n+2)) → ν n (A ×ˢ B) = 0 →
      (μ (n+2)).real A ^ (1 / ((n:ℝ) + 1)) + (μ (n+2)).real B ^ (1 / ((n:ℝ) + 1)) ≤ 1

def Avoids {d : ℕ} (S : Set (UnitVec d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, inner ℂ x.val y.val ≠ 0

/-- Montina, Conjecture 2, including attainment, without phase invariance. -/
def Montina (k : ℕ) : Prop :=
  IsGreatest {a : ℝ | ∃ S : Set (UnitVec (k+1)),
    NullMeasurableSet S (σ (k+1)) ∧ Avoids S ∧ (σ (k+1)).real S = a}
    ((1 / 2 : ℝ) ^ k)

def cap (k : ℕ) (r : ℝ) : Set (UnitVec (k+1)) :=
  {x | 1-r < ‖x.val 0‖ ^ 2}

def Theorem3 : Prop := ∀ n, TwoSet n
def MontinaConjecture : Prop := ∀ k, Montina k

end Xyeorexa
