/- The scalar second derivative test is adapted from LeanShadow,
   EllipticMaximum, Apache-2.0. See third_party/LeanShadow for provenance. -/
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

noncomputable section
open Filter
open scoped Topology
namespace Xyeorexa

structure TwoDerivs (f : ℝ → ℝ) (u v : ℝ) : Prop where
  nearby : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f t
  first : HasDerivAt f u 0
  second : HasDerivAt (deriv f) v 0

namespace TwoDerivs
variable {f g : ℝ → ℝ} {u v a b : ℝ}

theorem add (hf : TwoDerivs f u v) (hg : TwoDerivs g a b) :
    TwoDerivs (fun t => f t + g t) (u+a) (v+b) := by
  refine ⟨?_, hf.first.add hg.first, (hf.second.add hg.second).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hf.nearby, hg.nearby] with x hx hy
    exact hx.add hy
  · filter_upwards [hf.nearby, hg.nearby] with x hx hy
    exact (hx.hasDerivAt.add hy.hasDerivAt).deriv

theorem reverse (hf : TwoDerivs f u v) : TwoDerivs (fun t => f (-t)) (-u) v := by
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f (-t) :=
    (continuousAt_neg (x := (0:ℝ))).tendsto.eventually (by simpa using hf.nearby)
  have h1 := hf.first.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg neg_zero.symm
  have h2 := (hf.second.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg neg_zero.symm).neg
  refine ⟨?_, by simpa [Function.comp_def] using h1, ?_⟩
  · filter_upwards [hn] with t ht
    exact ht.comp t differentiableAt_id.neg
  · have he : HasDerivAt (fun t => -(deriv f (-t))) v 0 := by
      simpa [Function.comp_def] using! h2
    apply he.congr_of_eventuallyEq
    filter_upwards [hn] with t ht
    simpa [Function.comp_def] using (ht.hasDerivAt.comp t (hasDerivAt_id' t).neg).deriv

theorem compose (hf : TwoDerivs f u v) (hg : ContDiffAt ℝ 2 g (f 0)) :
    TwoDerivs (fun t => g (f t)) (deriv g (f 0) * u)
      (deriv (deriv g) (f 0) * u^2 + deriv g (f 0) * v) := by
  have hg₁ := (hg.differentiableAt (by decide)).hasDerivAt
  have hg₂ := ((hg.derivWithin (m := 1) (by decide)).differentiableAt (by decide)).hasDerivAt
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ g (f t) := by
    filter_upwards [hf.first.continuousAt.eventually (hg.eventually (by decide))] with t ht
    exact ht.differentiableAt (by decide)
  refine ⟨?_, hg₁.comp 0 hf.first, ?_⟩
  · filter_upwards [hf.nearby, hd] with t ht hg'
    exact hg'.comp t ht
  · have he := (hg₂.comp 0 hf.first).mul hf.second
    rw [hf.first.deriv] at he
    have he' : deriv (deriv g) (f 0) * u * u = deriv (deriv g) (f 0) * u^2 := by ring
    rw [he'] at he
    apply he.congr_of_eventuallyEq
    filter_upwards [hf.nearby, hd] with t ht hg'
    exact (hg'.hasDerivAt.comp t ht.hasDerivAt).deriv

theorem nonpos (hf : TwoDerivs f u v) (hm : IsLocalMax f 0) : v ≤ 0 := by
  rw [← hf.second.deriv]
  by_contra! h
  have hmin := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hf.first.continuousAt
  have heq : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [hm, hmin] with y hy hy'
    exact le_antisymm hy hy'
  have hz := heq.deriv.deriv_eq
  simp only [deriv_const', deriv_const] at hz
  linarith

end TwoDerivs
end Xyeorexa
