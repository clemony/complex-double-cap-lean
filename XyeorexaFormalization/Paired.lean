import XyeorexaFormalization.Transport
import XyeorexaFormalization.GramLift
import XyeorexaFormalization.GramLaw

/-! Feasibility under dual projective deformations of arbitrary sets. -/
noncomputable section
open MeasureTheory Set
namespace Xyeorexa
variable {n : ℕ}

theorem pair_quasi (T U : Change (n+2))
    (h : ∀ a b, inner ℂ (T a) (U b) = inner ℂ a b) :
    QuasiMeasurePreserving (Prod.map (rayTurn T) (rayTurn U)) (ν n) (ν n) :=
  transported_null (gram_law n) T U (fun x => gram_lift T U h x (turn T x) (turn_val T x))

theorem pair_zero_image (T U : Change (n+2))
    (h : ∀ a b, inner ℂ (T a) (U b) = inner ℂ a b)
    {A B : Set (Ray (n+2))} (hz : ν n (A ×ˢ B) = 0) :
    ν n ((rayTurn T '' A) ×ˢ (rayTurn U '' B)) = 0 := by
  have h' (a b) : inner ℂ (T.symm a) (U.symm b) = inner ℂ a b := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using (h (T.symm a) (U.symm b)).symm
  refine measure_mono_null ?_ ((pair_quasi T.symm U.symm h').preimage_null hz)
  rintro ⟨_,_⟩ ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩
  simpa only [mem_preimage, Prod.map_apply, rayTurn_inv, mem_prod] using And.intro hx hy

end Xyeorexa
