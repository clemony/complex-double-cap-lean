import XyeorexaFormalization.Axis
/-!
# Local conditions at an interior maximum
These predicates apply to arbitrary C² objectives with positive derivative at the
contact mass. They do not assume a violation, the optimal value, or a cap profile.
-/
noncomputable section
open Set MeasureTheory
namespace Xyeorexa

structure Contact (n : ℕ) (h : ℝ → ℝ) (A B : Set (Ray (n+2))) : Prop where
  maximum : Maximum n h A B
  left : (μ (n+2)).real A ∈ Ioo (0:ℝ) 1
  right : (μ (n+2)).real B ∈ Ioo (0:ℝ) 1
  smooth : ContDiffAt ℝ 2 h ((μ (n+2)).real A)
  increasing : 0 < deriv h ((μ (n+2)).real A)

/-- The nonzero-gradient condition of §§06–07A, proved in Nonvanishing. -/
def Nonvanishing (n : ℕ) : Prop :=
  ∀ h A B, Contact n h A B → ∃ z, axisMoment A z ≠ 0

/-- The first derivative condition in every axial direction, proved in Stationary. -/
def Stationarity (n : ℕ) : Prop :=
  ∀ h A B, Contact n h A B → ∀ z, axisMoment B z =
    deriv h ((μ (n+2)).real A) * axisMoment A z

/-- Only the restriction of the Hessian contraction to a most negative
gradient eigendirection is needed here. See SecondVariation for the full test. -/
def SecondVariation (n : ℕ) : Prop :=
  ∀ h A B, Contact n h A B → ∀ z, (∀ w, axisMoment A w ≤ axisMoment A z) →
    let a := (μ (n+2)).real A
    0 ≤ -deriv (deriv h) a * (axisMoment A z)^2 - 2*n*deriv h a*axisMoment A z

theorem twoSet_of_variation {n : ℕ} (hc : CapDistribution n)
    (hk : IsCompactOperator (funk n)) (hnz : Nonvanishing n) (hv : SecondVariation n) :
    TwoSet n := by
  by_contra hf
  obtain ⟨ε, he, A, B, hm, ha, hb, _⟩ := maximum_of_violation n hk hf
  have ht : Contact n (tilt n ε) A B :=
    ⟨hm, ha, hb, tilt_smooth _ _ ha.1, tilt_deriv_pos _ he ha⟩
  obtain ⟨z, hp, hmax⟩ := exists_max_axis A hm.1.nullMeasurableSet (hnz _ _ _ ht)
  exact curvature_contradiction n he ha hp
    (moment_bound hc _ hm.1.nullMeasurableSet z) (hv _ _ _ ht z hmax)

theorem profile_smooth (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ContDiffAt ℝ 2 (profile n) a := by
  have hr : ContDiffAt ℝ 2 (root n) a := Real.contDiffAt_rpow_const_of_ne ha.ne'
  exact contDiffAt_const.sub ((contDiffAt_const.sub hr).pow (n+1))

theorem profile_second (n : ℕ) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    deriv (deriv (profile n)) a = -(n:ℝ)*slope n a / width n a := by
  refine ((slope_deriv n ha).congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
  exact (profile_deriv n hx.1).deriv

theorem equality_lower {n : ℕ} (hn : 0 < n) {a β : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hp : 0 < β)
    (h : 0 ≤ -deriv (deriv (profile n)) a * β^2 - 2*n*deriv (profile n) a*β) :
    2 * width n a ≤ β := by
  rw [profile_second n ha, (profile_deriv n ha.1).deriv] at h
  have hw := width_pos n ha
  have hs := slope_pos n ha
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)*slope n a*β by positivity)
  field_simp at h
  linarith

theorem complementary_width {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (he : root n a + root n b = 1) :
    slope n a * (2 * width n a) = 2 * width n b := by
  have hb' : b = (1 - root n a) ^ (n+1) := by
    rw [show 1 - root n a = root n b by linarith, root_pow _ hb]
  unfold slope width
  rw [show 1 - root n b = root n a by linarith, hb', pow_succ]
  field_simp

theorem rigid_borel {n : ℕ} (hn : 0 < n) (hc : CapDistribution n)
    (hnz : Nonvanishing n) (hv : SecondVariation n) (hs : Stationarity n)
    (ht : TwoSet n) (A B : Set (Ray (n+2))) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hz : ν n (A ×ˢ B) = 0)
    (ha : (μ (n+2)).real A ∈ Ioo (0:ℝ) 1) (hb : (μ (n+2)).real B ∈ Ioo (0:ℝ) 1)
    (he : root n ((μ (n+2)).real A) + root n ((μ (n+2)).real B) = 1) :
    ∃ z : UnitVec (n+2), ∃ r ∈ Ioo (0:ℝ) 1,
      A =ᵐ[μ (n+2)] rayCap z r ∧ B =ᵐ[μ (n+2)] rayCap z (1-r) := by
  let a := (μ (n+2)).real A
  let b := (μ (n+2)).real B
  have hr : root n b = 1 - root n a := by exact eq_sub_of_add_eq' he
  have heq : b + profile n a = 1 := by
    unfold profile
    rw [← hr, root_pow _ hb.1.le]
    ring
  have hm : Maximum n (profile n) A B := by
    refine ⟨hA, hB, hz, ?_⟩
    intro C D hC hD hzero
    exact ((profile_iff n (prob_box _ _) measureReal_nonneg).mp (ht C D hC hD hzero)).trans heq.ge
  have hc' : Contact n (profile n) A B := by
    refine ⟨hm, ha, hb, profile_smooth n ha.1, ?_⟩
    rw [(profile_deriv n ha.1).deriv]
    exact slope_pos n ha
  obtain ⟨z,hp,hmax⟩ := exists_max_axis A hA.nullMeasurableSet (hnz _ _ _ hc')
  have hlow := equality_lower hn ha hp (hv _ _ _ hc' z hmax)
  refine ⟨z, root n a, root_interior n ha, moment_rigidity hc A hA z hlow, ?_⟩
  rw [← hr]
  apply moment_rigidity hc B hB
  rw [hs _ _ _ hc' z, (profile_deriv n ha.1).deriv,
    ← complementary_width ha.1 hb.1.le he]
  exact mul_le_mul_of_nonneg_left hlow (slope_pos n ha).le

/-- Pass to Borel cores before maximizing. Null sets on either side are harmless. -/
theorem rigidity_of_variation (j : ℕ) (hc : CapDistribution (j+1))
    (hnz : Nonvanishing (j+1)) (hv : SecondVariation (j+1)) (hs : Stationarity (j+1))
    (ht : TwoSet (j+1)) : Rigidity j := by
  intro A B hA hB hz ha hb he
  obtain ⟨C,hC,hcm,hca⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨D,hD,hdm,hdb⟩ := hB.exists_measurable_subset_ae_eq
  have he' : root (j+1) ((μ (j+3)).real A) + root (j+1) ((μ (j+3)).real B) = 1 := by
    simpa only [root, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using he
  rw [← measureReal_congr hca] at ha he'
  rw [← measureReal_congr hdb] at hb he'
  obtain ⟨z, r, hr, h₁, h₂⟩ := rigid_borel (Nat.succ_pos j) hc hnz hv hs ht C D hcm hdm
    (measure_mono_null (prod_mono hC hD) hz) ha hb he'
  exact ⟨z, r, hr, hca.symm.trans h₁, hdb.symm.trans h₂⟩

end Xyeorexa
