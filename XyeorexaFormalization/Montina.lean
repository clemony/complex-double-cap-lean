import XyeorexaFormalization.Incidence
/-!
From the two-set inequality to the upper bound on the whole completed sphere.
Only compact cores are projected. The lower bound is the separate cap-volume calculation.
-/
noncomputable section
open Set MeasureTheory Metric
namespace Xyeorexa

theorem cap_open (k : ℕ) (r : ℝ) : IsOpen (cap k r) :=
  isOpen_lt continuous_const
    (((PiLp.continuous_apply 2 _ (0 : Fin (k+1))).comp continuous_subtype_val).norm.pow 2)

/-- Bessel for an arbitrary complex orthogonal pair in the original sphere. -/
theorem pair_bessel {k : ℕ} (x y : UnitVec (k+1)) (h : inner ℂ x.val y.val = 0) :
    ‖x.val 0‖ ^ 2 + ‖y.val 0‖ ^ 2 ≤ 1 := by
  let v := fun b : Bool => if b then y.val else x.val
  have hf : inner ℂ y.val x.val = 0 := by
    rw [← inner_conj_symm, h, map_zero]
  have ho : Orthonormal ℂ v := by
    refine ⟨by intro i; cases i <;> simp [v], ?_⟩
    intro i j hij
    cases i <;> cases j <;> simp_all [v]
  have h₁ := ho.sum_inner_products_le (s := Finset.univ)
    (EuclideanSpace.single (0 : Fin (k+1)) (1 : ℂ))
  simp only [Fintype.sum_bool, v, Bool.false_eq_true, ↓reduceIte,
    EuclideanSpace.inner_single_right, one_mul, RCLike.norm_conj] at h₁
  simpa [add_comm] using h₁

theorem complementary_avoid (k : ℕ) (r : ℝ) :
    ∀ x ∈ cap k r, ∀ y ∈ cap k (1-r), inner ℂ x.val y.val ≠ 0 := by
  intro x hx y hy ho
  change 1-r < ‖x.val 0‖ ^ 2 at hx
  change 1-(1-r) < ‖y.val 0‖ ^ 2 at hy
  linarith [pair_bessel x y ho]

theorem cap_avoids (k : ℕ) : Avoids (cap k (1/2)) := by
  have h := complementary_avoid k (1/2)
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at h
  exact h

theorem compact_image_area {d : ℕ} [NeZero d] {K : Set (UnitVec d)}
    (hc : IsCompact K) : (σ d).real K ≤ (μ d).real (ray '' K) := by
  have hm := (hc.image ray_continuous).measurableSet
  rw [measureReal_def, measureReal_def, ← (ray_preserving d).measure_preimage hm.nullMeasurableSet]
  exact measureReal_mono (subset_preimage_image _ _)

/-- Taking the same set twice and undoing the positive real root. -/
theorem root_diagonal {a : ℝ} (ha : 0 ≤ a) {n : ℕ}
    (h : a ^ (1 / ((n:ℝ)+1)) + a ^ (1 / ((n:ℝ)+1)) ≤ 1) :
    a ≤ (1/2 : ℝ) ^ (n+1) := by
  have he : a ^ (1 / ((n:ℝ)+1)) ≤ 1/2 := by linarith
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg ha _) he (n+1)
  rw [one_div, ← Nat.cast_add_one, Real.rpow_inv_natCast_pow ha (Nat.succ_ne_zero n)] at hpow
  exact hpow

/-- Pointwise avoidance implies incidence zero on *compact* ray images,
then inner approximation covers any set measurable in the completion. -/
theorem sphere_upper_of_twoSet (n : ℕ) (ht : TwoSet n)
    (A : Set (UnitVec (n+2))) (hA : NullMeasurableSet A (σ (n+2))) (ha : Avoids A) :
    (σ (n+2)).real A ≤ (1 / 2 : ℝ) ^ (n+1) := by
  apply compact_test hA (by positivity)
  intro K hK hc
  have hR := (hc.image ray_continuous).measurableSet
  have hinc := no_incidence hc hc (fun x hx y hy => ha x (hK hx) y (hK hy))
  exact (compact_image_area hc).trans (root_diagonal measureReal_nonneg
    (ht _ _ hR.nullMeasurableSet hR.nullMeasurableSet hinc))

theorem montina_one : Montina 0 := by
  have hc : cap 0 (1/2) = univ := by
    refine eq_univ_of_forall fun x => ?_
    have h := unit_norm x
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at h
    change 1-(1:ℝ)/2 < ‖x.val 0‖ ^ 2
    rw [h]
    norm_num
  constructor
  · exact ⟨_, (cap_open 0 _).measurableSet.nullMeasurableSet,
      cap_avoids 0, by rw [hc]; simp⟩
  · rintro _ ⟨S, _, _, rfl⟩
    exact (measureReal_mono (subset_univ S)).trans_eq (by simp)

theorem montina_of_twoSet_and_volume (n : ℕ) (ht : TwoSet n)
    (hv : (σ (n+2)).real (cap (n+1) (1/2)) = (1/2 : ℝ)^(n+1)) : Montina (n+1) := by
  constructor
  · exact ⟨_, (cap_open _ _).measurableSet.nullMeasurableSet, cap_avoids _, hv⟩
  · rintro _ ⟨S, hs, ha, rfl⟩
    exact sphere_upper_of_twoSet n ht S hs ha

end Xyeorexa
