/- Adapted from LeanShadow, ZonalKernelCompactness, Apache-2.0.
   General row and column laws and local imports. See third_party/LeanShadow. -/
import XyeorexaFormalization.Upstream.ContinuousKernelOperator
import XyeorexaFormalization.Upstream.SignedKernelBound
import XyeorexaFormalization.Upstream.KernelMeasureBound
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Compactness from a common zonal density

If every row and column of a continuous statistic has the same law, an
integrable scalar density on that law defines a compact L² operator. The proof
approximates the density in L¹ by bounded continuous functions and controls
the operator norm of each error using its constant row and column masses.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal BoundedContinuousFunction

namespace Xyeorexa.Zonal

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (m : Measure X) [IsProbabilityMeasure m]

def rowMap (g : C(X × X, ℝ)) (x : X) : X → ℝ := fun y => g (x, y)

def columnMap (g : C(X × X, ℝ)) (y : X) : X → ℝ := fun x => g (x, y)

omit [CompactSpace X] [SecondCountableTopology X] in
theorem rowMap_measurable (g : C(X × X, ℝ)) (x : X) :
    Measurable (rowMap g x) := by
  exact (g.continuous.comp (continuous_const.prodMk continuous_id)).measurable

omit [CompactSpace X] [SecondCountableTopology X] in
theorem columnMap_measurable (g : C(X × X, ℝ)) (y : X) :
    Measurable (columnMap g y) := by
  exact (g.continuous.comp (continuous_id.prodMk continuous_const)).measurable

omit [IsProbabilityMeasure m] [CompactSpace X] [SecondCountableTopology X] in
theorem row_integrable (g : C(X × X, ℝ)) (rho : Measure ℝ)
    (hrow : ∀ x, Measure.map (rowMap g x) m = rho)
    (k : ℝ → ℝ) (hk : Measurable k) (hi : Integrable k rho) (x : X) :
    Integrable (fun y => k (g (x, y))) m := by
  have hm : Integrable k (m.map (rowMap g x)) := by rw [hrow x]; exact hi
  exact (integrable_map_measure hk.aestronglyMeasurable
    ((rowMap_measurable g x).aemeasurable)).mp hm

omit [IsProbabilityMeasure m] [CompactSpace X] [SecondCountableTopology X] in
theorem column_integrable (g : C(X × X, ℝ)) (rho : Measure ℝ)
    (hcol : ∀ y, Measure.map (columnMap g y) m = rho)
    (k : ℝ → ℝ) (hk : Measurable k) (hi : Integrable k rho) (y : X) :
    Integrable (fun x => k (g (x, y))) m := by
  have hm : Integrable k (m.map (columnMap g y)) := by rw [hcol y]; exact hi
  exact (integrable_map_measure hk.aestronglyMeasurable
    ((columnMap_measurable g y).aemeasurable)).mp hm

omit [IsProbabilityMeasure m] [CompactSpace X] [SecondCountableTopology X] in
theorem row_integral (g : C(X × X, ℝ)) (rho : Measure ℝ)
    (hrow : ∀ x, Measure.map (rowMap g x) m = rho)
    (k : ℝ → ℝ) (hk : Measurable k) (x : X) :
    (∫ y, k (g (x, y)) ∂m) = ∫ t, k t ∂rho := by
  rw [← hrow x]
  symm
  exact integral_map ((rowMap_measurable g x).aemeasurable) hk.aestronglyMeasurable

omit [IsProbabilityMeasure m] [CompactSpace X] [SecondCountableTopology X] in
theorem column_integral (g : C(X × X, ℝ)) (rho : Measure ℝ)
    (hcol : ∀ y, Measure.map (columnMap g y) m = rho)
    (k : ℝ → ℝ) (hk : Measurable k) (y : X) :
    (∫ x, k (g (x, y)) ∂m) = ∫ t, k t ∂rho := by
  rw [← hcol y]
  symm
  exact integral_map ((columnMap_measurable g y).aemeasurable) hk.aestronglyMeasurable

def continuousKernel (g : C(X × X, ℝ)) (q : ℝ →ᵇ ℝ) : C(X × X, ℝ) :=
  ⟨fun z => q (g z), q.continuous.comp g.continuous⟩

omit [CompactSpace X] in
theorem product_integrable (g : C(X × X, ℝ)) (rho : Measure ℝ)
    (hrow : ∀ x, Measure.map (rowMap g x) m = rho)
    (hcol : ∀ y, Measure.map (columnMap g y) m = rho)
    (k : ℝ → ℝ) (hk : Measurable k) (h0 : ∀ t, 0 ≤ k t)
    (hi : Integrable k rho) (u v : Lp ℝ 2 m) :
    Integrable (fun z : X × X => k (g z) * (u z.1 * v z.2)) (m.prod m) := by
  let c := ∫ t, k t ∂rho
  have hc : 0 ≤ c := integral_nonneg h0
  exact ShadowVerification.KernelMeasure.product_integrable m (fun z => k (g z))
    (hk.comp g.continuous.measurable) (fun z => h0 (g z)) c hc
    (fun x => row_integrable m g rho hrow k hk hi x)
    (fun y => column_integrable m g rho hcol k hk hi y)
    (fun x => row_integral m g rho hrow k hk x)
    (fun y => column_integral m g rho hcol k hk y) u v

theorem norm_error (g : C(X × X, ℝ)) (rho : Measure ℝ)
    (hrow : ∀ x, Measure.map (rowMap g x) m = rho)
    (hcol : ∀ y, Measure.map (columnMap g y) m = rho)
    (k : ℝ → ℝ) (hk : Measurable k) (h0 : ∀ t, 0 ≤ k t)
    (hi : Integrable k rho)
    (T : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m)
    (hp : ∀ u v, inner ℝ u (T v) =
      ∫ z : X × X, k (g z) * (u z.1 * v z.2) ∂m.prod m)
    (q : ℝ →ᵇ ℝ) (hq : Integrable q rho) :
    ‖T - ShadowVerification.ContinuousKernel.operator m m (continuousKernel g q)‖ ≤
      ∫ t, ‖k t - q t‖ ∂rho := by
  let r : ℝ → ℝ := fun t => k t - q t
  let R : ℝ := ∫ t, ‖r t‖ ∂rho
  have hrm : Measurable r := hk.sub q.continuous.measurable
  have hri : Integrable r rho := hi.sub hq
  have hrni : Integrable (fun t => ‖r t‖) rho := hri.norm
  have hc : 0 ≤ R := integral_nonneg (fun _ => norm_nonneg _)
  have hdiff (u v : Lp ℝ 2 m) :
      inner ℝ u ((T - ShadowVerification.ContinuousKernel.operator m m (continuousKernel g q)) v) =
        ∫ z : X × X, r (g z) * (u z.1 * v z.2) ∂m.prod m := by
    rw [sub_apply, inner_sub_right, hp,
      ShadowVerification.ContinuousKernel.pairing]
    rw [← integral_sub (product_integrable m g rho hrow hcol k hk h0 hi u v)
      (ShadowVerification.ContinuousKernel.product_integrable m m (continuousKernel g q) u v)]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change k (g z) * (u z.1 * v z.2) - q (g z) * (u z.1 * v z.2) =
        (k (g z) - q (g z)) * (u z.1 * v z.2)
      ring
  apply ShadowVerification.SignedKernel.norm_le m (fun z : X × X => r (g z))
    (hrm.comp g.continuous.measurable) R hc
    (fun x => row_integrable m g rho hrow (fun t => ‖r t‖) hrm.norm hrni x)
    (fun y => column_integrable m g rho hcol (fun t => ‖r t‖) hrm.norm hrni y)
    (fun x => row_integral m g rho hrow (fun t => ‖r t‖) hrm.norm x)
    (fun y => column_integral m g rho hcol (fun t => ‖r t‖) hrm.norm y)
    (T - ShadowVerification.ContinuousKernel.operator m m (continuousKernel g q)) hdiff

set_option linter.style.haveILetI false in
/- A common row and column law turns an integrable nonnegative density into a
compact operator, without requiring its squared density to be integrable. -/
theorem compact (g : C(X × X, ℝ)) (rho : Measure ℝ)
    (hrow : ∀ x, Measure.map (rowMap g x) m = rho)
    (hcol : ∀ y, Measure.map (columnMap g y) m = rho)
    (k : ℝ → ℝ) (hk : Measurable k) (h0 : ∀ t, 0 ≤ k t)
    (hi : Integrable k rho)
    (T : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m)
    (hp : ∀ u v, inner ℝ u (T v) =
      ∫ z : X × X, k (g z) * (u z.1 * v z.2) ∂m.prod m) :
    IsCompactOperator T := by
  let x := Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure m)
  have hρ : IsProbabilityMeasure rho := by
    rw [← hrow x]
    infer_instance
  letI : IsProbabilityMeasure rho := hρ
  have he (j : ℕ) : ∃ q : ℝ →ᵇ ℝ,
      (∫ t, ‖k t - q t‖ ∂rho) ≤ 1 / ((j : ℝ) + 1) ∧ Integrable q rho :=
    Integrable.exists_boundedContinuous_integral_sub_le hi (by positivity)
  choose q hq hqi using he
  let K (j : ℕ) := ShadowVerification.ContinuousKernel.operator m m (continuousKernel g (q j))
  have he (j : ℕ) : ‖T - K j‖ ≤ 1 / ((j : ℝ) + 1) := by
    simpa only [K] using (norm_error m g rho hrow hcol k hk h0 hi T hp (q j) (hqi j)).trans (hq j)
  have ht : Tendsto K atTop (𝓝 T) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h := squeeze_zero (fun j => norm_nonneg (T - K j)) he
      tendsto_one_div_add_atTop_nhds_zero_nat
    convert h using 1
    funext j
    exact norm_sub_rev _ _
  exact isCompactOperator_of_tendsto ht
    (Eventually.of_forall fun j =>
      ShadowVerification.ContinuousKernel.compact m m (continuousKernel g (q j)))

end Xyeorexa.Zonal
