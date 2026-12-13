import XyeorexaFormalization.Exclusion
import XyeorexaFormalization.SharpCell

/-! Final finite duality and volume implications, kept separate from Theorem 3. -/
noncomputable section
open Matrix Set MeasureTheory
open scoped ComplexOrder
namespace Xyeorexa

def Represents (d : ℕ) : Prop :=
  ∀ L : Mat d →ₗ[ℝ] ℝ, ∃ Y : Mat d, Y.IsHermitian ∧ Y.trace.re = L 1 ∧
    ∀ u : Vec d, (inner ℂ u (Y.toEuclideanLin u)).re = L (Matrix.vecMulVec u.ofLp (star u.ofLp))

theorem finite_sdp_of_representation (n : ℕ) (hr : Represents (n+2)) : FiniteSDP n := by
  intro F hf hne m hm hl
  obtain ⟨L,hL,hp⟩ := Exclusion.finite_functional hf hne hm.1.le hl
  obtain ⟨Y,hY,htr,hq⟩ := hr L
  refine ⟨Y,hY,(htr.trans hL).symm.le,?_⟩
  intro x hx u
  rw [hq, ← Exclusion.born_rank_one x u]
  exact hp _ hx _ (Matrix.posSemidef_vecMulVec_self_star _)

theorem volume_of_finite_sdp (hs : ∀ n, FiniteSDP n) (hc : ∀ n, CapTest (n+2)) :
    Theorem2 :=
  theorem2_of_finite_dual_and_test (fun n => finiteDual_of_sdp (hs n)) hc

end Xyeorexa
