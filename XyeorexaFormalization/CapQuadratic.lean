import XyeorexaFormalization.Caps
noncomputable section
namespace Xyeorexa

theorem cap_quadratic {d : ℕ} (x z : UnitVec d) (y : Vec d) {L s : ℝ}
    (hL : 0 < L) (hs : 0 < s)
    (hcap : 1 - (1-L)*s/(s+L) ≤ overlap z x) :
    (L+s)*‖inner ℂ z.val y‖^2 - s*‖y‖^2 ≤ ‖inner ℂ x.val y‖^2 := by
  let α := inner ℂ x.val z.val
  let c : ℂ := α / (1+(s:ℂ))
  let u := (s:ℂ)⁻¹ • (z.val - c • x.val)
  let W := fun v : Vec d =>
    (WithLp.toLp 2 (inner ℂ x.val v, (Real.sqrt s : ℂ) • v) : WithLp 2 (ℂ × Vec d))
  have hsc : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd : 1 + (s:ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ) + s ≠ 0)
  have hu : inner ℂ x.val u = c := by
    have hxx : inner ℂ x.val x.val = 1 := by simp
    unfold u
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hxx]
    change (s:ℂ)⁻¹ * (α - c * 1) = c
    unfold c
    field_simp
    ring
  have hp (v : Vec d) : inner ℂ (W u) (W v) = inner ℂ z.val v := by
    change inner ℂ (inner ℂ x.val u) (inner ℂ x.val v) +
      inner ℂ ((Real.sqrt s : ℂ) • u) ((Real.sqrt s : ℂ) • v) = _
    rw [RCLike.inner_apply, hu, inner_smul_left, inner_smul_right]
    have ht : (starRingEnd ℂ) (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s:ℂ) := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs.le]
    rw [← mul_assoc _ _ (inner ℂ u v), ht]
    unfold u
    rw [inner_smul_left, inner_sub_left, inner_smul_left, map_inv₀, Complex.conj_ofReal,
      mul_inv_cancel_left₀ hsc]
    ring
  have hnorm : ‖W u‖ ^ 2 = (1 - overlap z x / (1+s)) / s := by
    have hz : inner ℂ z.val z.val = 1 := by simp
    have hx : inner ℂ z.val x.val = star α := (inner_conj_symm _ _).symm
    have hc : c * star α = ((overlap z x / (1+s) : ℝ) : ℂ) := by
      rw [show overlap z x = ‖α‖^2 by simp [overlap, α, norm_inner_symm]]
      unfold c
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
    have he := hp u
    rw [inner_self_eq_norm_sq_to_K] at he
    conv_rhs at he => unfold u
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hz, hx, hc] at he
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      div_eq_inv_mul]
    exact he
  have hw : ‖W y‖ ^ 2 = ‖inner ℂ x.val y‖^2 + s*‖y‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖inner ℂ x.val y‖^2 + ‖(Real.sqrt s : ℂ) • y‖^2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hs.le]
  have hcsSq : ‖inner ℂ z.val y‖ ^ 2 ≤
      ((1 - overlap z x / (1+s)) / s) * (‖inner ℂ x.val y‖^2 + s*‖y‖^2) := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (W u) (W y)) 2
    rw [hp, mul_pow, hnorm, hw] at hh
    exact hh
  have hfactor : (1 - overlap z x / (1+s)) / s ≤ 1 / (s+L) := by
    have hden : 0 < 1+s := by linarith
    have hsum : 0 < s+L := by linarith
    have hdiv := div_le_div_of_nonneg_right hcap (le_of_lt hden)
    have htop : 1 - overlap z x / (1+s) ≤ s/(s+L) := by
      calc
        _ ≤ 1 - (1 - (1-L)*s/(s+L))/(1+s) := by linarith
        _ = s/(s+L) := by field_simp [ne_of_gt hden, ne_of_gt hsum]; ring
    calc
      (1 - overlap z x / (1+s)) / s ≤ (s/(s+L))/s := div_le_div_of_nonneg_right htop hs.le
      _ = 1/(s+L) := by field_simp [ne_of_gt hs]
  have hnonneg : 0 ≤ ‖inner ℂ x.val y‖ ^ 2 + s * ‖y‖ ^ 2 := by positivity
  have hquot : ‖inner ℂ z.val y‖ ^ 2 ≤
      (‖inner ℂ x.val y‖ ^ 2 + s * ‖y‖ ^ 2) / (s+L) := by
    calc
      _ ≤ ((1 - overlap z x / (1+s)) / s) *
          (‖inner ℂ x.val y‖ ^ 2 + s * ‖y‖ ^ 2) := hcsSq
      _ ≤ (1/(s+L)) * (‖inner ℂ x.val y‖ ^ 2 + s * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hfactor hnonneg
      _ = _ := by ring
  have hmain := (le_div_iff₀ (by linarith : 0 < s+L)).mp hquot
  linarith

end Xyeorexa

