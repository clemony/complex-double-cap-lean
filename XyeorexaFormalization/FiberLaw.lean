import XyeorexaFormalization.GramLaw

set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Xyeorexa

private def fiberSplit (n : ℕ) :
    Vec (n+1) ≃ₗᵢ[ℂ] WithLp 2 (Vec 1 × Vec n) := by
  let e : Fin 1 ⊕ Fin n ≃ Fin (n+1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 1 ⊕ Fin n => ℂ))

private def fiberLift {n : ℕ} (V : Frame n) : Frame (n+1) :=
  ((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := Vec (n+1))).symm) <|
    (fiberSplit n).trans <|
      (LinearIsometryEquiv.withLpProdCongr 2
        (LinearIsometryEquiv.refl ℂ (Vec 1))
        ((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := Vec n)) V)).trans (fiberSplit n).symm

private def fiberTail {n : ℕ} (x : Vec (n+1)) : Vec n :=
  WithLp.toLp 2 (fun i : Fin n => x i.succ)

private def fiberEmbed {n : ℕ} (x : Vec n) : Vec (n+1) :=
  WithLp.toLp 2 (Fin.cons (0 : ℂ) (fun i : Fin n => x i))


private theorem fiberSplit_snd {n : ℕ} (x : Vec (n+1)) :
    (fiberSplit n x).snd = fiberTail x := by
  simp [fiberSplit, fiberTail, PiLp.sumPiLpEquivProdLpPiLp,
    LinearEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
    finSumFinEquiv_apply_right]


private theorem fiberTail_embed {n : ℕ} (x : Vec n) :
    fiberTail (fiberEmbed x) = x := by
  ext i
  simp [fiberTail, fiberEmbed]

private theorem fiberSplit_fst {n : ℕ} (x : Vec (n+1)) :
    (fiberSplit n x).fst = WithLp.toLp 2 (fun i : Fin 1 => x (Fin.cast (by omega) (Fin.castAdd n i))) := by
  simp [fiberSplit, PiLp.sumPiLpEquivProdLpPiLp,
    LinearEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
    finSumFinEquiv_apply_left]

private theorem fiberEmbed_fst {n : ℕ} (x : Vec n) :
    (fiberSplit n (fiberEmbed x)).fst = 0 := by
  have hidx : Fin.cast (by omega : 1 + n = n + 1) (Fin.castAdd n (0 : Fin 1)) =
      (0 : Fin (n+1)) := by
    apply Fin.ext
    simp
  rw [fiberSplit_fst]
  ext i
  fin_cases i
  simp [fiberEmbed, hidx]

private theorem fiberEmbed_norm {n : ℕ} (x : Vec n) :
    ‖fiberEmbed x‖ = ‖x‖ := by
  have hsq : ‖fiberEmbed x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← (fiberSplit n).norm_map, WithLp.prod_norm_sq_eq_of_L2,
      fiberEmbed_fst, fiberSplit_snd, fiberTail_embed]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem fiberOrtho {n : ℕ} (y : UnitVec (n+1)) :
    orthoPart (basisPoint (0 : Fin (n+1))) y.val = fiberEmbed (fiberTail y.val) := by
  ext i
  induction i using Fin.cases with
  | zero =>
      simp only [orthoPart, basisPoint]
      rw [EuclideanSpace.inner_single_left]
      simp [fiberEmbed, fiberTail]
  | succ i =>
      simp [orthoPart, fiberEmbed, fiberTail, basisPoint, EuclideanSpace.inner_single_left]



private theorem fiberLift_tail {n : ℕ} (V : Frame n) (y : UnitVec (n+1)) :
    fiberTail (act (fiberLift V) y).val =
      ((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := Vec n)) V) (fiberTail y) := by
  have hsplit : fiberSplit n ((act (fiberLift V) y).val) =
      (LinearIsometryEquiv.withLpProdCongr 2
        (LinearIsometryEquiv.refl ℂ (Vec 1))
        ((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := Vec n)) V))
        (fiberSplit n y.val) := by
    apply (fiberSplit n).symm.injective
    simp [fiberLift, act, LinearIsometryEquiv.withLpProdCongr_apply]
  have h := congrArg (fun z : WithLp 2 (Vec 1 × Vec n) => z.snd) hsplit
  simpa [fiberSplit_snd, LinearIsometryEquiv.withLpProdCongr_apply] using h

private def fiberTailUnit {n : ℕ} [NeZero n] (y : UnitVec (n+1)) : UnitVec n :=
  directUnit (basisPoint (0 : Fin n)) (fiberTail y.val)

private theorem directUnit_measurable {n : ℕ} (x : UnitVec n) :
    Measurable (fun v : Vec n => directUnit x v) := by
  classical
  have heq : (fun v : Vec n => (directUnit x v).val) =
      fun v => if v = 0 then x.val else ‖v‖⁻¹ • v := by
    funext v
    by_cases hv : v = 0
    · simp [directUnit, hv]
    · rw [directUnit_val x v hv, ite_eq_right hv]
  apply Measurable.subtype_mk (f := fun v : Vec n => (directUnit x v).val)
  rw [heq]
  exact Measurable.ite (isClosed_singleton.measurableSet)
    measurable_const (measurable_id.norm.inv.smul measurable_id)

private theorem fiberTailUnit_measurable {n : ℕ} [NeZero n] :
    Measurable (fiberTailUnit (n := n)) := by
  have ht : Measurable (fiberTail (n := n)) := by
    apply Continuous.measurable
    unfold fiberTail
    fun_prop
  exact (directUnit_measurable (basisPoint (0 : Fin n))).comp
    (ht.comp measurable_subtype_coe)

private theorem fiberTail_ae_nonzero (j : ℕ) :
    ∀ᵐ y : UnitVec (j+3) ∂σ (j+3), fiberTail (n := j+2) y.val ≠ 0 := by
  let : NeZero (j+2) := ⟨by omega⟩
  filter_upwards [orthoPart_ae (n := j+1) (basisPoint (0 : Fin (j+3)))] with y hy
  intro ht
  apply hy
  rw [fiberOrtho]
  have hembed : fiberEmbed (0 : Vec (j+2)) = 0 := by
    ext i
    induction i using Fin.cases with
    | zero => simp [fiberEmbed]
    | succ i => simp [fiberEmbed]
  simp [ht, hembed]

private theorem fiberTailUnit_act_ae {j : ℕ} (V : Frame (j+2)) :
    ∀ᵐ y : UnitVec (j+3) ∂σ (j+3),
      fiberTailUnit (act (fiberLift V) y) = act V (fiberTailUnit y) := by
  let : NeZero (j+2) := ⟨by omega⟩
  filter_upwards [fiberTail_ae_nonzero j] with y hy
  have hmap : ((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := Vec (j+2))) V)
      (fiberTail y.val) ≠ 0 := by
    intro h
    apply hy
    apply ((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := Vec (j+2))) V).injective
    simpa using h
  have hnorm : ‖((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := Vec (j+2))) V)
      (fiberTail y.val)‖ = ‖fiberTail y.val‖ := by
    exact ((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := Vec (j+2))) V).norm_map _
  apply Subtype.ext
  simp only [fiberTailUnit, fiberLift_tail]
  rw [directUnit_val _ _ hmap]
  unfold act
  change ‖((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := Vec (j+2))) V)
      (fiberTail y.val)‖⁻¹ • ((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := Vec (j+2))) V)
      (fiberTail y.val) =
    ((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := Vec (j+2))) V)
      (directUnit (basisPoint 0) (fiberTail y.val)).val
  rw [directUnit_val _ _ hy, hnorm]
  calc
    _ = ((‖fiberTail y.val‖⁻¹ : ℝ) : ℂ) •
        ((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := Vec (j+2))) V) (fiberTail y.val) := by
          rw [Complex.coe_smul]
    _ = ((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := Vec (j+2))) V)
        (((‖fiberTail y.val‖⁻¹ : ℝ) : ℂ) • fiberTail y.val) := by
          rw [LinearIsometryEquiv.map_smul]
    _ = _ := by rw [Complex.coe_smul]

private theorem fiberOrbitLaw {n : ℕ} [NeZero n] (z : UnitVec n) :
    MeasurePreserving (fun V : Frame n => act V z) (haar n) (σ n) := by
  obtain ⟨W, hW⟩ := frame_sends (0 : Fin n) z
  have hmul : MeasurePreserving (· * W) (haar n) (haar n) :=
    ⟨(continuous_mul_const W).measurable, right_invariance W⟩
  have heq : (fun V : Frame n => act V z) =
      (fun V => act V (basisPoint 0)) ∘ (· * W) := by
    funext V
    simp [act_mul, hW]
  rw [heq]
  exact (basis_orbit_law (0 : Fin n)).comp hmul

private theorem fiberTailLaw (j : ℕ) :
    MeasurePreserving (fiberTailUnit (n := j+2)) (σ (j+3)) (σ (j+2)) := by
  let n := j+2
  let : NeZero n := ⟨by dsimp [n]; omega⟩
  have hf : Measurable (fiberTailUnit (n := n)) := fiberTailUnit_measurable
  refine ⟨hf, ?_⟩
  ext B hB
  rw [Measure.map_apply hf hB]
  let T : Set (Frame n × UnitVec (n+1)) :=
    {z | act z.1 (fiberTailUnit z.2) ∈ B}
  have hT : MeasurableSet T := by
    have hpair : Measurable (fun z : Frame n × UnitVec (n+1) =>
        (z.1, fiberTailUnit z.2)) := measurable_fst.prodMk
          (hf.comp measurable_snd)
    exact hB.preimage (act_continuous.measurable.comp hpair)
  let g (y : UnitVec (n+1)) : ℝ≥0∞ :=
    haar n ((fun V : Frame n => (V, y)) ⁻¹' T)
  have hg : Measurable g := measurable_measure_prodMk_right hT
  have hdouble :
      (∫⁻ y, g y ∂σ (n+1)) =
        ∫⁻ V, σ (n+1) (Prod.mk V ⁻¹' T) ∂haar n := by
    have heq := (Measure.prod_apply_symm (μ := haar n) (ν := σ (n+1)) hT).symm.trans
      (Measure.prod_apply hT)
    simpa [g] using heq
  have hVsection (V : Frame n) :
      σ (n+1) (Prod.mk V ⁻¹' T) = σ (n+1) (fiberTailUnit (n := n) ⁻¹' B) := by
    have hA : MeasurableSet (fiberTailUnit (n := n) ⁻¹' B) := hB.preimage hf
    have hAE : Prod.mk V ⁻¹' T =ᵐ[σ (n+1)]
        (fun y => fiberTailUnit (act (fiberLift V) y)) ⁻¹' B := by
      filter_upwards [fiberTailUnit_act_ae (j := j) V] with y hy
      simp [T, hy]
    calc
      _ = σ (n+1) ((fun y => fiberTailUnit (act (fiberLift V) y)) ⁻¹' B) :=
        measure_congr hAE
      _ = σ (n+1) (act (fiberLift V) ⁻¹' (fiberTailUnit (n := n) ⁻¹' B)) := rfl
      _ = σ (n+1) (fiberTailUnit (n := n) ⁻¹' B) :=
        (σ_invariant (fiberLift V)).measure_preimage hA.nullMeasurableSet
  have hysection (y : UnitVec (n+1)) :
      g y = σ n B := by
    have hOrbit := fiberOrbitLaw (fiberTailUnit y)
    change haar n ((fun V : Frame n => act V (fiberTailUnit y)) ⁻¹' B) = σ n B
    exact hOrbit.measure_preimage hB.nullMeasurableSet
  have hdoubleRight :
      (∫⁻ y, g y ∂σ (n+1)) = σ (n+1) (fiberTailUnit (n := n) ⁻¹' B) := by
    rw [hdouble]
    calc
      _ = ∫⁻ V, σ (n+1) (fiberTailUnit (n := n) ⁻¹' B) ∂haar n := by
        apply lintegral_congr
        intro V
        exact hVsection V
      _ = σ (n+1) (fiberTailUnit (n := n) ⁻¹' B) := by simp [lintegral_const]
  have hiterated :
      (∫⁻ y, g y ∂σ (n+1)) = σ n B := by
    calc
      _ = ∫⁻ y, σ n B ∂σ (n+1) := by
        apply lintegral_congr
        intro y
        exact hysection y
      _ = σ n B := by simp [lintegral_const]
  exact hdoubleRight.symm.trans hiterated

private def fiberScore {d : ℕ} (x p : UnitVec d) (y : UnitVec d) : ℝ :=
  1 - overlap p (directUnit x (orthoPart x y.val))

private def fiberCanonicalScore (j : ℕ) (y : UnitVec (j+3)) : ℝ :=
  fiberScore (basisPoint (0 : Fin (j+3))) (basisPoint (1 : Fin (j+3))) y

private def fiberTailScore {j : ℕ} (y : UnitVec (j+3)) : ℝ :=
  1 - overlap (basisPoint (0 : Fin (j+2))) (fiberTailUnit y)

private def fiberBaseScore {n : ℕ} [NeZero n] (y : UnitVec n) : ℝ :=
  1 - overlap (basisPoint (0 : Fin n)) y

private theorem overlap_basisPoint {d : ℕ} (i : Fin d) (y : UnitVec d) :
    overlap (basisPoint i) y = ‖y.val i‖ ^ 2 := by
  simp [overlap, basisPoint, EuclideanSpace.inner_single_left]

private theorem fiberBaseScore_measurable {n : ℕ} [NeZero n] :
    Measurable (@fiberBaseScore n _) := by
  unfold fiberBaseScore overlap
  fun_prop

private theorem fiberScore_measurable {d : ℕ} (x p : UnitVec d) :
    Measurable (fun y : UnitVec d => fiberScore x p y) := by
  unfold fiberScore
  have hOrtho : Measurable (fun y : UnitVec d => orthoPart x y.val) := by
    apply Continuous.measurable
    unfold orthoPart
    fun_prop
  have hUnit : Measurable (fun y : UnitVec d => directUnit x (orthoPart x y.val)) :=
    (directUnit_measurable x).comp hOrtho
  unfold overlap
  fun_prop

private theorem fiberTailScore_measurable (j : ℕ) :
    Measurable (fiberTailScore (j := j)) := by
  let : NeZero (j+2) := ⟨by omega⟩
  unfold fiberTailScore
  exact (fiberBaseScore_measurable (n := j+2)).comp fiberTailUnit_measurable

private theorem fiberCanonical_ae_tail (j : ℕ) :
    (fiberCanonicalScore j) =ᵐ[σ (j+3)] (fiberTailScore (j := j)) := by
  let : NeZero (j+2) := ⟨by omega⟩
  filter_upwards [fiberTail_ae_nonzero j] with y ht
  have hEmbed : fiberEmbed (fiberTail (n := j+2) y.val) ≠ 0 := by
    intro hzero
    apply ht
    calc
      fiberTail (n := j+2) y.val =
          fiberTail (fiberEmbed (fiberTail (n := j+2) y.val)) :=
            (fiberTail_embed _).symm
      _ = fiberTail 0 := congrArg (fiberTail (n := j+2)) hzero
      _ = 0 := by ext i; rfl
  have hnorm : ‖fiberEmbed (fiberTail (n := j+2) y.val)‖ =
      ‖fiberTail (n := j+2) y.val‖ := fiberEmbed_norm _
  have hcoord :
      (directUnit (basisPoint (0 : Fin (j+3)))
        (fiberEmbed (fiberTail (n := j+2) y.val))).val (1 : Fin (j+3)) =
      (fiberTailUnit y).val (0 : Fin (j+2)) := by
    simp only [fiberTailUnit]
    rw [directUnit_val _ _ hEmbed, directUnit_val _ _ ht, hnorm]
    simp [fiberEmbed, fiberTail]
  unfold fiberCanonicalScore fiberTailScore fiberScore
  rw [fiberOrtho, overlap_basisPoint, overlap_basisPoint, hcoord]

private theorem fiberDirectUnit_act {d : ℕ} (U : Frame d) (x y : UnitVec d) :
    directUnit (act U x) (orthoPart (act U x) (act U y).val) =
      act U (directUnit x (orthoPart x y.val)) := by
  have he : orthoPart (act U x) (act U y).val = U.val (orthoPart x y.val) := by
    simp [orthoPart, act, Unitary.inner_map_map]
  suffices h : directUnit (act U x) (orthoPart (act U x) (act U y).val) =
      act U (directUnit x (orthoPart x y.val)) by exact h
  rw [he]
  by_cases hz : orthoPart x y.val = 0
  · simp [directUnit, hz]
  have hU : U.val (orthoPart x y.val) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [Unitary.norm_map]; exact norm_ne_zero_iff.mpr hz)
  apply Subtype.ext
  rw [directUnit_val _ _ hU, Unitary.norm_map]
  change _ = U.val (directUnit x (orthoPart x y.val)).val
  rw [directUnit_val _ _ hz]
  exact ((U.val.restrictScalars ℝ).map_smul _ _).symm

private theorem overlap_act {d : ℕ} (U : Frame d) (x y : UnitVec d) :
    overlap (act U x) (act U y) = overlap x y := by
  simp [overlap, act, Unitary.inner_map_map]

private theorem fiberScore_rotate {j : ℕ} (x p : UnitVec (j+3))
    (V : Frame (j+3))
    (hx : act V (basisPoint (0 : Fin (j+3))) = x)
    (hp : act V (basisPoint (1 : Fin (j+3))) = p)
    (y : UnitVec (j+3)) :
    fiberScore x p (act V y) = fiberCanonicalScore j y := by
  change 1 - overlap p (directUnit x (orthoPart x (act V y).val)) =
    1 - overlap (basisPoint (1 : Fin (j+3)))
      (directUnit (basisPoint (0 : Fin (j+3)))
        (orthoPart (basisPoint (0 : Fin (j+3))) y.val))
  rw [← hx, ← hp, fiberDirectUnit_act, overlap_act]

private theorem fiberCanonical_law (j : ℕ) :
    ∀ A : Set ℝ, MeasurableSet A →
      σ (j+3) ((fiberCanonicalScore j) ⁻¹' A) =
        σ (j+2) ((fiberBaseScore (n := j+2)) ⁻¹' A) := by
  let : NeZero (j+2) := ⟨by omega⟩
  intro A hA
  have htail := fiberTailLaw j
  have hbase := fiberBaseScore_measurable (n := j+2)
  have hbasePre : MeasurableSet ((fiberBaseScore (n := j+2)) ⁻¹' A) :=
    hA.preimage hbase
  calc
    _ = σ (j+3) ((fiberTailScore (j := j)) ⁻¹' A) := by
      apply measure_congr
      filter_upwards [fiberCanonical_ae_tail j] with y hy
      change fiberCanonicalScore j y ∈ A ↔ fiberTailScore y ∈ A
      rw [hy]
    _ = σ (j+3) (fiberTailUnit ⁻¹' ((fiberBaseScore (n := j+2)) ⁻¹' A)) := rfl
    _ = σ (j+2) ((fiberBaseScore (n := j+2)) ⁻¹' A) :=
      (fiberTailLaw j).measure_preimage hbasePre.nullMeasurableSet

private theorem fiberScore_law {j : ℕ} (x p : UnitVec (j+3))
    (hxp : inner ℂ x.val p.val = 0) :
    ∀ A : Set ℝ, MeasurableSet A →
      σ (j+3) ((fiberScore x p) ⁻¹' A) =
        σ (j+2) ((fiberBaseScore (n := j+2)) ⁻¹' A) := by
  intro A hA
  obtain ⟨V, h0, h1⟩ := frame_sends_orthogonal_pair x p hxp
  have hf : Measurable (fiberScore x p) := fiberScore_measurable x p
  have hcanonical := fiberCanonical_law j A hA
  have hrot : (fun y : UnitVec (j+3) => fiberScore x p (act V y)) =
      fiberCanonicalScore j := funext (fiberScore_rotate x p V h0 h1)
  have hset : act V ⁻¹' ((fiberScore x p) ⁻¹' A) =
      (fiberCanonicalScore j) ⁻¹' A := by
    change (fun y : UnitVec (j+3) => fiberScore x p (act V y)) ⁻¹' A = _
    rw [hrot]
  have hpre :
      σ (j+3) ((fiberScore x p) ⁻¹' A) =
        σ (j+3) ((fiberCanonicalScore j) ⁻¹' A) := by
    have hApre : MeasurableSet ((fiberScore x p) ⁻¹' A) := hA.preimage hf
    calc
      _ = σ (j+3) (act V ⁻¹' ((fiberScore x p) ⁻¹' A)) :=
        (σ_invariant V).measure_preimage hApre.nullMeasurableSet |>.symm
      _ = σ (j+3) ((fiberCanonicalScore j) ⁻¹' A) := by rw [hset]
  exact hpre.trans hcanonical

/-- The law of the orthogonalized overlap is the one-coordinate law in the smaller sphere. -/
theorem fiber_law {j : ℕ} (x p : UnitVec (j+3))
    (hp : inner ℂ x.val p.val = 0) :
    (σ (j+3)).map
      (fun y => 1 - overlap p (directUnit x (orthoPart x y.val))) =
      (σ (j+2)).map (fun y => 1 - overlap (basisPoint (0 : Fin (j+2))) y) := by
  let : NeZero (j+2) := ⟨by omega⟩
  have hf := fiberScore_measurable x p
  have hg := fiberBaseScore_measurable (n := j+2)
  change (σ (j+3)).map (fiberScore x p) =
    (σ (j+2)).map (fiberBaseScore (n := j+2))
  ext A hA
  rw [Measure.map_apply hf hA, Measure.map_apply hg hA]
  exact fiberScore_law x p hp A hA

end Xyeorexa
end
