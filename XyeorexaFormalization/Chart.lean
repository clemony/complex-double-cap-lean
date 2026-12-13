import XyeorexaFormalization.AreaModel
import XyeorexaFormalization.Paired
import Mathlib.Analysis.Analytic.Constructions

/-! Coordinates X ↦ 1+X on all complex-linear maps, with the real analytic dual. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Xyeorexa
variable {d : ℕ}

instance endC_complete (d : ℕ) : CompleteSpace (EndC d) := FiniteDimensional.completeSpace ℂ _

def asChange {T : EndC d} (ht : IsUnit T) : Change d :=
  ContinuousLinearEquiv.ofUnit ht.unit

@[simp] theorem asChange_map {T : EndC d} (ht : IsUnit T) :
    (asChange ht).toContinuousLinearMap = T := ht.unit_spec

@[simp] theorem asChange_apply {T : EndC d} (ht : IsUnit T) (x : Vec d) :
    asChange ht x = T x := by
  change (asChange ht).toContinuousLinearMap x = T x
  rw [asChange_map]

theorem change_unit (T : Change d) : IsUnit T.toContinuousLinearMap := ⟨T.toUnit,rfl⟩

private theorem near_unit_aux {E : Type*} [NormedRing E] [CompleteSpace E] :
    ∀ᶠ X : E in 𝓝 0, IsUnit (1+X) := by
  have h : Continuous (fun X : E => 1+X) := continuous_const.add continuous_id
  exact h.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (by simp))

theorem near_unit (d : ℕ) : ∀ᶠ X : EndC d in 𝓝 0, IsUnit (1+X) := by
  exact near_unit_aux

def dualOp (T : EndC d) := Ring.inverse (star T)

theorem dual_unit {T : EndC d} (ht : IsUnit T) : IsUnit (dualOp T) := ht.star.ringInverse

@[simp] theorem dual_one : dualOp (1 : EndC d) = 1 := by simp [dualOp]

theorem dual_mul {T S : EndC d} (ht : IsUnit T) :
    dualOp (T*S) = dualOp T * dualOp S := by
  rw [dualOp, star_mul, Ring.inverse_mul (Or.inr ht.star)]
  rfl

theorem inner_dual {T : EndC d} (ht : IsUnit T) (a b : Vec d) :
    inner ℂ (asChange ht a) (asChange (dual_unit ht) b) = inner ℂ a b := by
  rw [asChange_apply, asChange_apply, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint]
  have he : (star T) (dualOp T b) = b := by
    change (star T * Ring.inverse (star T)) b = b
    rw [Ring.mul_inverse_cancel _ ht.star]
    rfl
  rw [he]

theorem dual_unique {T S : EndC d} (ht : IsUnit T)
    (h : ∀ a b, inner ℂ (T a) (S b) = inner ℂ a b) :
    dualOp T = S := by
  have he : star T * S = 1 := by
    ext1 b
    apply ext_inner_left ℂ
    intro a
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact h a b
  unfold dualOp
  calc
    _ = Ring.inverse (star T) * (star T * S) := by rw [he, mul_one]
    _ = S := by rw [← mul_assoc, Ring.inverse_mul_cancel _ ht.star, one_mul]

private theorem dual_analytic_aux {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] [StarRing E] [StarModule ℝ E] [ContinuousStar E] :
    AnalyticAt ℝ (fun T : E => Ring.inverse (star T)) 1 := by
  let L : E →L[ℝ] E :=
    { toFun := star
      map_add' := fun x y => star_add x y
      map_smul' := by intro r a; simp [star_smul]
      cont := continuous_star }
  have he : L 1 = 1 := star_one _
  have hi : AnalyticAt ℝ Ring.inverse (L 1) := by
    rw [he]
    exact analyticAt_inverse (𝕜 := ℝ) (1 : Eˣ)
  exact hi.comp (L.analyticAt 1)

theorem dual_analytic : AnalyticAt ℝ (@dualOp d) 1 := dual_analytic_aux

def conjOp (U : Frame d) (T : EndC d) : EndC d := star U.val * T * U.val

theorem conj_norm (U : Frame d) (T : EndC d) : ‖conjOp U T‖ = ‖T‖ := by
  change ‖(U⁻¹ : Frame d).val * T * U.val‖ = _
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

theorem conj_cont (T : EndC d) : Continuous (fun U => conjOp U T) :=
  by unfold conjOp; fun_prop

theorem conj_smul (U : Frame d) (t : ℝ) (X : EndC d) :
    conjOp U (t • X) = t • conjOp U X := by
  ext1 v
  change star U.val (t • X (U.val v)) = t • star U.val (X (U.val v))
  exact ((star U.val).restrictScalars ℝ).map_smul _ _

theorem conj_one (X : EndC d) : conjOp 1 X = X := by
  change star (1:EndC d) * X * 1 = _
  simp

theorem conj_add (U : Frame d) (X : EndC d) : conjOp U (1+X) = 1+conjOp U X := by
  rw [conjOp, mul_add, add_mul, mul_one, U.property.1]
  rfl

theorem dual_conj (U : Frame d) {T : EndC d} (ht : IsUnit T) :
    dualOp (conjOp U T) = conjOp U (dualOp T) := by
  have hu : IsUnit U.val := ⟨⟨U.val, star U.val, U.property.2, U.property.1⟩, rfl⟩
  have hU : dualOp U.val = U.val := dual_unique hu (fun _ _ => Unitary.inner_map_map U _ _)
  have hV : dualOp (star U.val) = star U.val :=
    dual_unique hu.star (fun a b => Unitary.inner_map_map (U⁻¹ : Frame d) a b)
  rw [conjOp, dual_mul (hu.star.mul ht), dual_mul hu.star, hU, hV]
  rfl

end Xyeorexa
