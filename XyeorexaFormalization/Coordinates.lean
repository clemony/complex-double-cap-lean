import XyeorexaFormalization.Montina
import Mathlib
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace Xyeorexa

/-- Distinguish the first complex coordinate. We need only the ratio of volumes. -/
def splitCoord (n : ℕ) : Vec (n+1) ≃L[ℂ] ℂ × (Fin n → ℂ) :=
  ((WithLp.linearEquiv 2 ℂ _).trans
    ((LinearEquiv.piCongrLeft' ℂ (fun _ => ℂ) (finSuccEquiv n)).trans
      (LinearEquiv.piOptionEquivProd ℂ))).toContinuousLinearEquiv

theorem splitCoord_apply (n : ℕ) (x : Vec (n+1)) :
    splitCoord n x = (x 0, fun j : Fin n => x j.succ) := by
  rfl

theorem splitCoord_ratio {n : ℕ} (A B : Set (ℂ × (Fin n → ℂ))) {c : ℝ≥0∞}
    (h : volume A = c * volume B) :
    volume (splitCoord n ⁻¹' A) = c * volume (splitCoord n ⁻¹' B) := by
  let e := splitCoord n
  have emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  let := e.isAddHaarMeasure_map volume
  have hvol : (volume : Measure (ℂ × (Fin n → ℂ))) = volume.prod volume := rfl
  let : (volume : Measure (ℂ × (Fin n → ℂ))).IsAddHaarMeasure := by
    rw [hvol]
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℂ) (volume : Measure (Fin n → ℂ))
  have hm := Measure.isAddLeftInvariant_eq_smul ((volume : Measure (Vec (n+1))).map e) volume
  rw [← emb.map_apply, ← emb.map_apply, hm, smul_apply, smul_apply,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, h, mul_left_comm]

end Xyeorexa
