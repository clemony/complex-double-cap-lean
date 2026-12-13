import XyeorexaFormalization.BornBound
import XyeorexaFormalization.ClosedCaps
/-! Sharp examples for the two independent volume bounds. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Xyeorexa
open Cell Ellipsoid

theorem radius_strict (n : ℕ) {m b : ℝ} (hm : m ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hlt : m < b) :
    radiusSq n b < radiusSq n m := by
  have h0 := hm.1
  have h1 := hb.2
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hs : (n:ℝ)*b ≤ (n:ℝ)+1-b := by nlinarith
  have ht := Real.sqrt_le_sqrt hs
  have hu := Real.sqrt_lt_sqrt (show 0 ≤ (n:ℝ)+1-b by linarith)
    (show (n:ℝ)+1-b < (n:ℝ)+1-m by linarith)
  have hv := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlt.le hn)
  unfold radiusSq
  apply pow_lt_pow_left₀ _ (div_nonneg (sub_nonneg.mpr ht) (by positivity)) (by decide)
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith

theorem radius_range (n : ℕ) {m : ℝ} (hm : m ∈ Ioc (0:ℝ) 1) :
    radiusSq n m ∈ Icc (0:ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have ht := radius_strict n ⟨le_rfl,zero_le_one⟩ ⟨hm.1.le,hm.2⟩ hm.1
  refine ht.le.trans ?_
  change scalarProfile n 0 ≤ 1
  rw [scalarProfile_zero]
  exact inv_le_one_of_one_le₀ (by simp)

theorem sharp_parameters {k : ℕ} (hk : 0 < k) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    ∃ L s : ℝ, 0 < L ∧ 0 < s ∧ L - (k:ℝ)*s = m ∧
      (1-L)*s/(s+L) = radiusSq k m := by
  let L := scalarOptimizer k m
  have hi : m < L ∧ L < 1 := scalar_optimizer_interior hk hm.1 hm.2
  have hp := hm.1.trans hi.1
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨L, (L-m)/(k:ℝ), hp, div_pos (sub_pos.mpr hi.1) hk', ?_, ?_⟩
  · field_simp
    ring
  · have he := (scalar_factor_eq_profile_iff hk hm.1.le hm.2.le hi.1.le hi.2.le hp).mpr rfl
    have hden : 0 < ((k:ℝ)+1)*L - m := by nlinarith
    have hs : (L-m)/(k:ℝ) + L = (((k:ℝ)+1)*L-m)/(k:ℝ) := by field_simp; ring
    rw [hs]
    change _ = scalarProfile k m
    rw [← he]
    field_simp

theorem closed_cap_nonempty {d : ℕ} (z : UnitVec d) {r : ℝ} (hr : 0 ≤ r) :
    (closedRayCap z r).Nonempty := by
  refine ⟨ray z,z,?_,rfl⟩
  change 1-r ≤ ‖inner ℂ z.val z.val‖^2
  rw [inner_self_eq_norm_sq_to_K, unit_norm]
  simpa using hr

def CapTest (d : ℕ) : Prop :=
  ∀ (x z : UnitVec d) (y : Vec d) {L s : ℝ}, 0 < L → 0 < s →
    1 - (1-L)*s/(s+L) ≤ overlap z x →
    (L+s)*‖inner ℂ z.val y‖^2 - s*‖y‖^2 ≤ ‖inner ℂ x.val y‖^2

theorem positive_cap {k : ℕ} (hk : 0 < k) (hc : CapTest (k+1))
    (z : UnitVec (k+1)) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    m ≤ commonMass (closedRayCap z (radiusSq k m)) := by
  obtain ⟨L,s,hL,hs,he,hv⟩ := sharp_parameters hk hm
  have hn := closed_cap_nonempty z (radius_range k ⟨hm.1,hm.2.le⟩).1
  refine le_trans (le_of_eq ?_) (mass_of_quadratic _ hn z L s ?_)
  · rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, he]
  · rintro x ⟨y,hy,he'⟩ w
    apply hc x z w hL hs
    rw [hv, ← overlap_phase z he']
    exact hy

theorem cap_lower {k : ℕ} (hk : 0 < k) (hc : CapTest (k+1)) (z : UnitVec (k+1))
    {m : ℝ} (hm : m ∈ Ioc (0:ℝ) 1) : m ≤ commonMass (closedRayCap z (radiusSq k m)) := by
  rcases hm.2.eq_or_lt with h|h
  · subst m
    have hn := closed_cap_nonempty z (radius_range k hm).1
    by_contra! hlt
    obtain ⟨b,hb,hb'⟩ := exists_between hlt
    have h0 := (commonMass_nonneg _ hn).trans_lt hb
    have hs : closedRayCap z (radiusSq k 1) ⊆ closedRayCap z (radiusSq k b) := by
      apply image_mono
      intro x hx
      exact le_trans (sub_le_sub_left (radius_strict k ⟨h0.le,hb'.le⟩ ⟨zero_le_one,le_rfl⟩ hb').le _) hx
    exact hb.not_ge ((positive_cap hk hc z ⟨h0,hb'⟩).trans
      (commonMass_anti_mono hs hn (hn.mono hs)))
  · exact positive_cap hk hc z ⟨hm.1,h⟩

theorem critical_finite {n : ℕ} (hc : CapTest (n+2)) (z : UnitVec (n+2)) :
    finitePositive (rayCap z (1/((n:ℝ)+2))) := by
  intro F hF hf hne
  have hz : radiusSq (n+1) 0 = 1/((n:ℝ)+2) := by
    change scalarProfile (n+1) 0 = _
    rw [scalarProfile_zero, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, one_div]
  have hn : ∀ᶠ m in 𝓝[>] (0:ℝ), F ⊆ closedRayCap z (radiusSq (n+1) m) := by
    simp only [Set.subset_def, eventually_all_finite hf]
    intro q hq
    obtain ⟨x,hx,rfl⟩ := hF hq
    have he : 1 - radiusSq (n+1) 0 < overlap z x := by rw [hz]; exact hx
    have ht : Continuous (fun m => 1 - radiusSq (n+1) m) := by unfold radiusSq; fun_prop
    filter_upwards [(ht.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds he)]
      with m hm
    exact ⟨x, le_of_lt hm, rfl⟩
  obtain ⟨m,hinc,hm⟩ := (hn.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  exact hm.1.trans_le ((positive_cap (Nat.succ_pos n) hc z hm).trans
    (commonMass_anti_mono hinc hne (hne.mono hinc)))

theorem fixed_mass_of_dual {n : ℕ} (hd : FiniteDual n) (hc : CapTest (n+2)) :
    FixedMass n := by
  intro m hm
  refine ⟨fun S hS hl => fixed_bound_of_dual hd S hS hm hl, ?_⟩
  intro z
  let C := closedRayCap z (radiusSq (n+1) m)
  have hn : C.Nonempty := closed_cap_nonempty z (radius_range (n+1) hm).1
  have hv : (μ (n+2)).real C = _ :=
    closed_cap_mass (cap_distribution n) z (radius_range (n+1) hm)
  have hl := cap_lower (Nat.succ_pos n) hc z hm
  refine ⟨hn, le_antisymm ?_ hl, hv⟩
  by_contra! h
  have hb : commonMass C ∈ Ioc (0:ℝ) 1 :=
    ⟨hm.1.trans h, mass_le_one C hn⟩
  have hu := fixed_bound_of_dual hd C hn hb le_rfl
  rw [hv] at hu
  exact (pow_lt_pow_left₀ (radius_strict _ ⟨hm.1.le,hm.2⟩ ⟨hb.1.le,hb.2⟩ h)
    (radius_range (n+1) hb).1 (Nat.succ_ne_zero n)).not_ge hu

theorem open_endpoint_sharp {n : ℕ} (hc : CapTest (n+2)) (z : UnitVec (n+2)) :
    finitePositive (rayCap z (1/((n:ℝ)+2))) ∧
    (μ (n+2)).real (rayCap z (1/((n:ℝ)+2))) = (1/((n:ℝ)+2))^(n+1) := by
  refine ⟨critical_finite hc z, ?_⟩
  rw [rayCap_measure, cap_distribution n _ ⟨by positivity, ?_⟩]
  exact (div_le_one (by positivity : 0 < (n:ℝ)+2)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) n)])

theorem theorem2_of_finite_dual_and_test (hd : ∀ n, FiniteDual n)
    (hc : ∀ n, CapTest (n+2)) : Theorem2 :=
  fun n => ⟨fixed_mass_of_dual (hd n) (hc n),
    finite_bound_of_dual (hd n), open_endpoint_sharp (hc n)⟩

end Xyeorexa
