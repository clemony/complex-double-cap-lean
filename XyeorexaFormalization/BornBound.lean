import XyeorexaFormalization.WitnessCompact
import XyeorexaFormalization.CellMass
import Mathlib.Analysis.Matrix.Order
/-! Weak lower bounds for the actual POVM mass, and the fixed-mass upper reduction. -/
noncomputable section
open Matrix Set MeasureTheory
open scoped ComplexOrder MatrixOrder
namespace Xyeorexa
open Cell Ellipsoid
variable {d : ℕ}

theorem gram_square (v : Fin d → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖^2 := by
  rw [dotProduct_comm]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, Complex.ofReal_re]

def rowVec (B : Mat d) (i : Fin d) : Vec d := WithLp.toLp 2 (star (B i))

theorem born_gram (x : UnitVec d) (B : Mat d) :
    born (ray x) (Bᴴ * B) = ∑ i, ‖inner ℂ x.val (rowVec B i)‖^2 := by
  rw [born_ray_eq_quadratic, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, gram_square]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_inner_symm, EuclideanSpace.inner_eq_star_dotProduct]
  change ‖B i ⬝ᵥ x.val.ofLp‖^2 = ‖x.val.ofLp ⬝ᵥ star (star (B i))‖^2
  rw [star_star, dotProduct_comm]

theorem trace_gram (B : Mat d) :
    (Matrix.trace (Bᴴ * B)).re = ∑ i, ‖rowVec B i‖^2 := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
    EuclideanSpace.norm_sq_eq, rowVec, Pi.star_apply, norm_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem born_identity (z : UnitVec d) : born (ray z) 1 = 1 := by
  rw [born_ray_eq_quadratic, one_mulVec, gram_square, ← EuclideanSpace.norm_sq_eq, unit_norm, one_pow]

theorem born_sum (z : UnitVec d) {k : ℕ} {E : Fin k → Mat d} (h : isPOVM E) :
    ∑ i, born (ray z) (E i) = 1 := by
  unfold born
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, h.2]
  exact born_identity z

theorem mass_le_one (S : Set (Ray d)) (hne : S.Nonempty) : commonMass S ≤ 1 := by
  obtain ⟨x,hx⟩ := hne
  have he : isPOVM (fun _ : Fin 1 => (1 : Mat d)) := ⟨fun _ => PosSemidef.one, by simp⟩
  refine (commonMass_le_povmValue S ⟨x,hx⟩ _ he).trans ?_
  rw [povmValue, Fin.sum_univ_one]
  obtain ⟨z,rfl⟩ := ray_surjective x
  exact csInf_le (born_image_nonempty_bddBelow S ⟨_,hx⟩ _ PosSemidef.one).2
    ⟨_,hx,born_identity z⟩

theorem mass_of_quadratic (S : Set (Ray d)) (hne : S.Nonempty) (z : UnitVec d) (L s : ℝ)
    (hq : ∀ x : UnitVec d, ray x ∈ S → ∀ y : Vec d,
      (L+s)*‖inner ℂ z.val y‖^2 - s*‖y‖^2 ≤ ‖inner ℂ x.val y‖^2) :
    L - ((d:ℝ)-1)*s ≤ commonMass S := by
  apply le_csInf (massValues_nonempty S hne)
  rintro _ ⟨k,E,hE,rfl⟩
  have he (i : Fin k) : (L+s)*born (ray z) (E i) - s*(E i).trace.re ≤
      sInf ((fun x => born x (E i)) '' S) := by
    apply le_csInf (hne.image _)
    rintro _ ⟨q,hqS,rfl⟩
    obtain ⟨x,rfl⟩ := ray_surjective q
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hE.1 i).nonneg
    dsimp only
    rw [hB, Matrix.star_eq_conjTranspose, born_gram, trace_gram, born_gram,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => hq x hqS (rowVec B j)
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ => he i))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, born_sum z hE,
    ← Complex.re_sum, ← Matrix.trace_sum, hE.2]
  simp only [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  exact le_of_eq (by ring)

theorem fixed_bound_of_dual {n : ℕ} (hd : FiniteDual n)
    (S : Set (Ray (n+2))) (hS : S.Nonempty) {m : ℝ} (hm : m ∈ Ioc (0:ℝ) 1)
    (hl : m ≤ commonMass S) : (μ (n+2)).real S ≤ (radiusSq (n+1) m)^(n+1) := by
  apply volume_of_positive hm
  apply compact_positive hS hm.1.le
  intro F hF hf hne
  exact hd F hf hne m hm (hl.trans (commonMass_anti_mono hF hne hS))

end Xyeorexa
