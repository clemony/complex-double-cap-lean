import XyeorexaFormalization.Gram
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section

open Set Metric

namespace Xyeorexa

variable {d : ℕ}

/-- A linear lift of the Gram--Schmidt map, fixing the chosen unit direction. -/
theorem gram_lift {d : ℕ} (T U : Vec d ≃L[ℂ] Vec d)
    (h : ∀ a b : Vec d, inner ℂ (T a) (U b) = inner ℂ a b)
    (x : UnitVec d) (x' : UnitVec d)
    (hx : x'.val = ‖T x.val‖⁻¹ • T x.val) :
    ∃ L : Vec d ≃L[ℂ] Vec d, ∀ y : Vec d,
      orthoPart x' (L y) = U (orthoPart x y) := by
  classical
  let p : Vec d →L[ℂ] Vec d :=
    ContinuousLinearMap.id ℂ (Vec d) - (innerSL ℂ x.val).smulRight x.val
  let q : Vec d →L[ℂ] Vec d := (innerSL ℂ x.val).smulRight x'.val
  let f : Vec d →L[ℂ] Vec d := U.toContinuousLinearMap.comp p + q
  have hxx' : inner ℂ x'.val x'.val = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have horth (y : Vec d) : inner ℂ x.val (orthoPart x y) = 0 := by
    simp [orthoPart]
  have hdual (y : Vec d) : inner ℂ x'.val (U (orthoPart x y)) = 0 := by
    have hx' := hx
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (‖T x.val‖⁻¹)] at hx'
    rw [hx', inner_smul_left, h]
    simp [horth y]
  have hf (y : Vec d) : f y = U (orthoPart x y) + inner ℂ x.val y • x'.val := by
    simp [f, p, q, orthoPart, innerSL_apply_apply]
  have hfinner (y : Vec d) : inner ℂ x'.val (f y) = inner ℂ x.val y := by
    rw [hf y, inner_add_right, hdual y, inner_smul_right, hxx']
    simp
  have htarget (y : Vec d) : orthoPart x' (f y) = U (orthoPart x y) := by
    rw [orthoPart, hfinner y, hf y]
    simp [orthoPart]
  have hfinj : Function.Injective f := by
    intro y z hyz
    have hcoef : inner ℂ x.val y = inner ℂ x.val z := by
      calc
        inner ℂ x.val y = inner ℂ x'.val (f y) := (hfinner y).symm
        _ = inner ℂ x'.val (f z) := by rw [hyz]
        _ = inner ℂ x.val z := hfinner z
    have hperp : orthoPart x y = orthoPart x z := by
      apply U.injective
      have heq : U (orthoPart x y) + inner ℂ x.val y • x'.val =
          U (orthoPart x z) + inner ℂ x.val y • x'.val := by
        simpa [hf, hcoef] using hyz
      exact add_right_cancel heq
    calc
      y = orthoPart x y + inner ℂ x.val y • x.val := by
        simp [orthoPart, sub_add_cancel]
      _ = orthoPart x z + inner ℂ x.val z • x.val := by rw [hperp, hcoef]
      _ = z := by simp [orthoPart, sub_add_cancel]
  have hfsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective.mp hfinj)
  have hker : f.ker = ⊥ := LinearMap.ker_eq_bot.mpr hfinj
  have hrange : f.range = ⊤ := LinearMap.range_eq_top.mpr hfsurj
  refine ⟨ContinuousLinearEquiv.ofBijective f hker hrange, ?_⟩
  intro y
  exact htarget y

end Xyeorexa
