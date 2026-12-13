import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Hermitian

/-!
# The complex trace-free Hermitian contraction

The analytic part of the manuscript uses a trace-free Hermitian orthonormal frame.  This file
isolates the finite-dimensional algebra behind its equation (1).  `TraceFreeFrame` records the two
completeness identities of such a frame (reconstruction and the sandwich/Casimir identity); the
contraction theorem below is proved for every dimension and every frame satisfying those identities.
The explicit canonical matrix-unit completeness identity is included as a separate, unconditional
matrix theorem.
-/

noncomputable section

open Matrix BigOperators Finset

namespace Xyeorexa.HermitianAlgebra

abbrev CMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def tr {d : ℕ} (M : CMat d) : ℂ := Matrix.trace M

/-- A trace-free Hermitian frame, with the two completeness identities needed below. -/
structure TraceFreeFrame (d : ℕ) (ι : Type*) [Fintype ι] where
  H : ι → CMat d
  weight : ι → ℂ
  reconstruct : ∀ M : CMat d,
    (∑ i, (weight i * tr (H i * M)) • H i) = M - ((tr M) / (d : ℂ)) • (1 : CMat d)
  sandwich_eq : ∀ M : CMat d,
    (∑ i, weight i • (H i * M * H i)) = (tr M) • (1 : CMat d) - ((1 : ℂ) / (d : ℂ)) • M

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The weighted contraction of a coefficient matrix against products of frame elements. -/
def contract (F : TraceFreeFrame d ι) (Q : ι → ι → ℂ) : CMat d :=
  ∑ i, ∑ j, ((F.weight i * F.weight j) * Q i j) • (F.H i * F.H j)

/-- Coefficients of a matrix in the trace-free frame. -/
def coord (F : TraceFreeFrame d ι) (f : ι → ℂ) : CMat d :=
  ∑ i, (F.weight i * f i) • F.H i

def sandwich (F : TraceFreeFrame d ι) (M : CMat d) : CMat d :=
  ∑ i, F.weight i • (F.H i * M * F.H i)

theorem contract_add (F : TraceFreeFrame d ι) (A B : ι → ι → ℂ) :
    contract F (fun i j => A i j + B i j) = contract F A + contract F B := by
  classical
  unfold contract
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  simp only [mul_add, add_smul]

theorem contract_smul (F : TraceFreeFrame d ι) (c : ℂ) (A : ι → ι → ℂ) :
    contract F (fun i j => c * A i j) = c • contract F A := by
  classical
  change
    (∑ i, ∑ j, ((F.weight i * F.weight j) * (c * A i j)) • (F.H i * F.H j)) =
      c • (∑ i, ∑ j, ((F.weight i * F.weight j) * A i j) • (F.H i * F.H j))
  rw [Finset.smul_sum (s := Finset.univ) (r := c)
    (f := fun i => ∑ j, ((F.weight i * F.weight j) * A i j) • (F.H i * F.H j))]
  apply sum_congr rfl
  intro i hi
  rw [Finset.smul_sum (s := Finset.univ) (r := c)
    (f := fun j => ((F.weight i * F.weight j) * A i j) • (F.H i * F.H j))]
  apply sum_congr rfl
  intro j hj
  simp only [smul_smul]
  congr 1
  ring

theorem contract_rankOne (F : TraceFreeFrame d ι) (f g : ι → ℂ) :
    contract F (fun i j => f i * g j) = coord F f * coord F g := by
  classical
  calc
    contract F (fun i j => f i * g j) =
        ∑ i, ∑ j, ((F.weight i * f i) * (F.weight j * g j)) • (F.H i * F.H j) := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          congr 1
          ring
    _ = coord F f * coord F g := by
      simp only [coord, Finset.sum_mul_sum, mul_smul, smul_mul]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      congr 1
      simp

/-- The two pointwise coefficient arrays used in the Hessian calculation. -/
def aCoeff (F : TraceFreeFrame d ι) (P : CMat d) (i : ι) : ℂ := tr (F.H i * P)

def bCoeff (F : TraceFreeFrame d ι) (P : CMat d) (i j : ι) : ℂ :=
  ((tr (P * F.H i * F.H j) + tr (P * F.H j * F.H i)) / 2)

theorem coord_aCoeff (F : TraceFreeFrame d ι) (P : CMat d) :
    coord F (aCoeff F P) = P - ((tr P) / (d : ℂ)) • (1 : CMat d) := by
  classical
  simpa [coord, aCoeff] using F.reconstruct P

theorem contract_rawLeft (F : TraceFreeFrame d ι) (P : CMat d) :
    contract F (fun i j => tr (P * F.H i * F.H j)) =
      sandwich F P - ((1 : ℂ) / (d : ℂ)) • coord F (aCoeff F P) := by
  classical
  have hcycle (i j : ι) : tr (P * F.H i * F.H j) = tr (F.H i * F.H j * P) := by
    simpa [tr, Matrix.mul_assoc] using
      (Matrix.trace_mul_cycle (F.H i) (F.H j) P).symm
  have hrec (j : ι) :
      (∑ i, (F.weight i * tr (F.H i * F.H j * P)) • F.H i) =
        F.H j * P - ((tr (F.H j * P)) / (d : ℂ)) • (1 : CMat d) := by
    simpa [Matrix.mul_assoc] using F.reconstruct (F.H j * P)
  have hinner (j : ι) :
      (∑ i, ((F.weight i * F.weight j) * tr (F.H i * F.H j * P)) •
        (F.H i * F.H j)) =
        F.weight j • ((∑ i, (F.weight i * tr (F.H i * F.H j * P)) • F.H i) * F.H j) := by
    calc
      _ = ∑ i, (F.weight j • ((F.weight i * tr (F.H i * F.H j * P)) • F.H i * F.H j)) := by
        apply sum_congr rfl
        intro i _
        calc
          ((F.weight i * F.weight j) * tr (F.H i * F.H j * P)) • (F.H i * F.H j) =
              (F.weight j * (F.weight i * tr (F.H i * F.H j * P))) • (F.H i * F.H j) := by
                congr 1
                ring
          _ = F.weight j • ((F.weight i * tr (F.H i * F.H j * P)) • F.H i * F.H j) := by
                rw [smul_mul_assoc, smul_smul]
      _ = F.weight j • (∑ i, (F.weight i * tr (F.H i * F.H j * P)) • F.H i * F.H j) := by
        rw [Finset.smul_sum]
      _ = F.weight j • ((∑ i, (F.weight i * tr (F.H i * F.H j * P)) • F.H i) * F.H j) := by
        rw [Finset.sum_mul]
  unfold contract
  simp_rw [hcycle]
  rw [Finset.sum_comm]
  simp_rw [hinner, hrec]
  unfold sandwich coord aCoeff
  simp_rw [Matrix.sub_mul, smul_sub, smul_mul_assoc, Matrix.one_mul, Matrix.mul_assoc]
  rw [Finset.sum_sub_distrib]
  congr 1
  change (∑ x, F.weight x • (tr (F.H x * P) / (d : ℂ)) • F.H x) =
    (1 / (d : ℂ)) • ∑ i, (F.weight i * tr (F.H i * P)) • F.H i
  rw [(Finset.smul_sum (s := Finset.univ)
    (r := (1 : ℂ) / (d : ℂ))
    (f := fun i => (F.weight i * tr (F.H i * P)) • F.H i))]
  apply sum_congr rfl
  intro i _
  simp only [smul_smul, div_eq_mul_inv]
  congr 1
  ring

theorem contract_rawRight (F : TraceFreeFrame d ι) (P : CMat d) :
    contract F (fun i j => tr (P * F.H j * F.H i)) =
      sandwich F (1 : CMat d) * P - ((1 : ℂ) / (d : ℂ)) • coord F (aCoeff F P) := by
  classical
  have hcycle (i j : ι) : tr (P * F.H j * F.H i) = tr (F.H j * F.H i * P) := by
    simpa [tr, Matrix.mul_assoc] using
      (Matrix.trace_mul_cycle (F.H j) (F.H i) P).symm
  have hrec (i : ι) :
      (∑ j, (F.weight j * tr (F.H j * F.H i * P)) • F.H j) =
        F.H i * P - ((tr (F.H i * P)) / (d : ℂ)) • (1 : CMat d) := by
    simpa [Matrix.mul_assoc] using F.reconstruct (F.H i * P)
  have hinner (i : ι) :
      (∑ j, ((F.weight i * F.weight j) * tr (F.H j * F.H i * P)) •
        (F.H i * F.H j)) =
        F.weight i • (F.H i * (∑ j, (F.weight j * tr (F.H j * F.H i * P)) • F.H j)) := by
    calc
      _ = ∑ j, (F.weight i • (F.H i * ((F.weight j * tr (F.H j * F.H i * P)) • F.H j))) := by
        apply sum_congr rfl
        intro j _
        calc
          ((F.weight i * F.weight j) * tr (F.H j * F.H i * P)) • (F.H i * F.H j) =
              (F.weight i * (F.weight j * tr (F.H j * F.H i * P))) • (F.H i * F.H j) := by
                congr 1
                ring
          _ = F.weight i • (F.H i * ((F.weight j * tr (F.H j * F.H i * P)) • F.H j)) := by
                simp only [Matrix.mul_smul, smul_smul]
      _ = F.weight i • ∑ j, (F.weight j * tr (F.H j * F.H i * P)) • (F.H i * F.H j) := by
        simp_rw [Matrix.mul_smul]
        rw [← Finset.smul_sum]
      _ = F.weight i • (F.H i * ∑ j, (F.weight j * tr (F.H j * F.H i * P)) • F.H j) := by
        rw [Finset.mul_sum]
        simp_rw [Matrix.mul_smul]
  unfold contract
  simp_rw [hcycle]
  simp_rw [hinner, hrec]
  unfold sandwich coord aCoeff
  simp_rw [Matrix.mul_sub]
  simp_rw [Matrix.mul_smul]
  simp_rw [Matrix.mul_one]
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_mul]
    simp_rw [Matrix.smul_mul, ← Matrix.mul_assoc]
  · change (∑ x, F.weight x • (tr (F.H x * P) / (d : ℂ)) • F.H x) =
      (1 / (d : ℂ)) • ∑ i, (F.weight i * tr (F.H i * P)) • F.H i
    rw [(Finset.smul_sum (s := Finset.univ)
      (r := (1 : ℂ) / (d : ℂ))
      (f := fun i => (F.weight i * tr (F.H i * P)) • F.H i))]
    apply sum_congr rfl
    intro i _
    simp only [smul_smul, div_eq_mul_inv]
    congr 1
    ring
theorem contract_bCoeff (F : TraceFreeFrame d ι) (P : CMat d) :
    contract F (bCoeff F P) =
      ((1 : ℂ) / 2) • (sandwich F P + sandwich F (1 : CMat d) * P) -
        ((1 : ℂ) / (d : ℂ)) • coord F (aCoeff F P) := by
  classical
  have hb (i j : ι) : bCoeff F P i j =
      ((1 : ℂ) / 2) * (tr (P * F.H i * F.H j) + tr (P * F.H j * F.H i)) := by
    simp [bCoeff, div_eq_mul_inv]
    ring
  have hbEq : bCoeff F P = fun i j =>
      ((1 : ℂ) / 2) * (tr (P * F.H i * F.H j) + tr (P * F.H j * F.H i)) := by
    funext i j
    exact hb i j
  calc
    contract F (bCoeff F P) =
        ((1 : ℂ) / 2) •
          (contract F (fun i j => tr (P * F.H i * F.H j)) +
            contract F (fun i j => tr (P * F.H j * F.H i))) := by
      rw [hbEq, contract_smul, contract_add]
    _ = ((1 : ℂ) / 2) •
          ((sandwich F P - ((1 : ℂ) / (d : ℂ)) • coord F (aCoeff F P)) +
            (sandwich F (1 : CMat d) * P - ((1 : ℂ) / (d : ℂ)) • coord F (aCoeff F P))) := by
      rw [contract_rawLeft, contract_rawRight]
    _ = ((1 : ℂ) / 2) • (sandwich F P + sandwich F (1 : CMat d) * P) -
          ((1 : ℂ) / (d : ℂ)) • coord F (aCoeff F P) := by
      module

/-- The pointwise form of the complex coefficient identity in equation (1).  The hypotheses on
`P` are exactly the projector and normalization identities supplied by a unit vector. -/
theorem hessian_contraction (F : TraceFreeFrame d ι) (P : CMat d)
    (hP : P * P = P) (htr : tr P = 1) (hd : d ≠ 0) :
    ((4 : ℂ) * (d : ℂ)) •
      ((d + 1 : ℂ) • contract F (fun i j => aCoeff F P i * aCoeff F P j) -
        contract F (bCoeff F P)) =
      ((2 : ℂ) * ((d : ℂ) - 2)) • ((d : ℂ) • P - (1 : CMat d)) := by
  classical
  have htraceOne : tr (1 : CMat d) = (d : ℂ) := by
    simp [tr]
  have hcoord : coord F (aCoeff F P) = P - ((1 : ℂ) / (d : ℂ)) • (1 : CMat d) := by
    rw [coord_aCoeff, htr]
  have hsandP : sandwich F P = (1 : CMat d) - ((1 : ℂ) / (d : ℂ)) • P := by
    calc
      sandwich F P = (tr P) • (1 : CMat d) - ((1 : ℂ) / (d : ℂ)) • P := by
        simpa [sandwich] using F.sandwich_eq P
      _ = (1 : CMat d) - ((1 : ℂ) / (d : ℂ)) • P := by rw [htr]; simp
  have hsandOne : sandwich F (1 : CMat d) =
      ((d : ℂ) - ((1 : ℂ) / (d : ℂ))) • (1 : CMat d) := by
    calc
      sandwich F (1 : CMat d) = (tr (1 : CMat d)) • (1 : CMat d) -
          ((1 : ℂ) / (d : ℂ)) • (1 : CMat d) := by
        simpa [sandwich] using F.sandwich_eq (1 : CMat d)
      _ = ((d : ℂ) - ((1 : ℂ) / (d : ℂ))) • (1 : CMat d) := by
        rw [htraceOne]
        module
  rw [contract_rankOne, contract_bCoeff, hcoord, hsandP, hsandOne]
  simp [hP, Matrix.mul_sub, Matrix.sub_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hd]
  ring

/-- Canonical matrix units, included for a direct completeness check. -/
def E (i j : Fin d) : CMat d := Matrix.single i j 1

theorem E_mul_M_E (M : CMat d) (i j : Fin d) :
    E i j * M * E j i = Matrix.single i i (M j j) := by
  simp [E]

theorem sum_pair_condition (f : Fin d → Fin d → ℂ) (a b : Fin d) :
    (∑ i, ∑ j, if i = a ∧ j = b then f i j else 0) = f a b := by
  classical
  calc
    _ = ∑ i, if i = a then f i b else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases h : i = a
      · subst i
        simp
      · simp [h]
    _ = f a b := by simp

theorem sum_diagonal_condition (f : Fin d → ℂ) (a b : Fin d) :
    (∑ i, if i = a ∧ i = b then f i else 0) = if a = b then f a else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    simp
  · have hfalse (i : Fin d) : ¬(i = a ∧ i = b) := by
      intro h
      exact hab (h.1.symm.trans h.2)
    simp [hab, hfalse]

theorem matrixUnit_reconstruct (M : CMat d) :
    (∑ i, ∑ j, M i j • E i j) = M := by
  classical
  ext a b
  simpa [E, Matrix.single_apply] using sum_pair_condition (fun i j => M i j) a b

def diagonalPart (M : CMat d) : CMat d := fun i j => if i = j then M i i else 0

theorem diagonalUnit_reconstruct (M : CMat d) :
    (∑ i, tr (E i i * M) • E i i) = diagonalPart M := by
  classical
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.single_apply,
    diagonalPart]
  simp_rw [mul_ite, mul_one, mul_zero]
  have ht (i : Fin d) : tr (Matrix.single i i 1 * M) = M i i := by
    simpa [tr] using (Matrix.trace_single_mul i i (1 : ℂ) M)
  simp_rw [ht]
  exact sum_diagonal_condition (fun i => M i i) a b

theorem diagonalUnit_sandwich (M : CMat d) :
    (∑ i, E i i * M * E i i) = diagonalPart M := by
  classical
  ext a b
  simp only [Matrix.sum_apply, E_mul_M_E, Matrix.single_apply, diagonalPart]
  exact sum_diagonal_condition (fun i => M i i) a b

def offSym (i j : Fin d) : CMat d :=
  E i j + E j i

def offSkew (i j : Fin d) : CMat d :=
  Complex.I • (E i j - E j i)

theorem offPair_sandwich (M : CMat d) (i j : Fin d) :
    offSym i j * M * offSym i j + offSkew i j * M * offSkew i j =
      2 • (E i j * M * E j i + E j i * M * E i j) := by
  simp [offSym, offSkew, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc, smul_add, smul_sub, smul_smul]
  noncomm_ring

/-- Full complex matrix-unit sandwich completeness: `Σᵢⱼ Eᵢⱼ M Eⱼᵢ = tr(M) I`. -/
theorem matrixUnit_sandwich (M : CMat d) :
    (∑ i, ∑ j, E i j * M * E j i) = (tr M) • (1 : CMat d) := by
  classical
  ext a b
  by_cases hab : a = b
  · subst b
    simp [tr, E, Matrix.single_apply]
    rfl
  · have hnot : ∀ x : Fin d, ¬(x = a ∧ x = b) := by
      intro x hx
      exact hab (hx.1.symm.trans hx.2)
    simp [tr, E, hab, hnot]

theorem fullPair_sandwich (M : CMat d) :
    (∑ i, ∑ j, ((1 : ℂ) / 4) •
      (offSym i j * M * offSym i j + offSkew i j * M * offSkew i j)) =
      (tr M) • (1 : CMat d) := by
  classical
  have hpair (i j : Fin d) : ((1 : ℂ) / 4) •
      (offSym i j * M * offSym i j + offSkew i j * M * offSkew i j) =
      ((1 : ℂ) / 2) • (E i j * M * E j i + E j i * M * E i j) := by
    rw [offPair_sandwich]
    module
  simp_rw [hpair]
  simp_rw [smul_add, Finset.sum_add_distrib]
  simp_rw [← Finset.smul_sum]
  have hswap : (∑ i, ∑ j, E j i * M * E i j) =
      (∑ i, ∑ j, E i j * M * E j i) := by
    rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [matrixUnit_sandwich]
  module

theorem sum_pair_diagonal_off {α : Type*} [AddCommMonoid α]
    (f : Fin d → Fin d → α) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) +
      ∑ i, ∑ j, if i = j then 0 else f i j := by
  classical
  calc
    (∑ i, ∑ j, f i j) =
        ∑ i, ∑ j, ((if i = j then f i j else 0) + (if i = j then 0 else f i j)) := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          by_cases h : i = j <;> simp [h]
    _ = (∑ i, ∑ j, if i = j then f i j else 0) +
        ∑ i, ∑ j, if i = j then 0 else f i j := by
          simp_rw [Finset.sum_add_distrib]
    _ = (∑ i, f i i) + ∑ i, ∑ j, if i = j then 0 else f i j := by
          congr 1
          apply sum_congr rfl
          intro i _
          simp

def centeredSym (i j : Fin d) : CMat d :=
  if _h : i = j then 2 • (E i i - ((1 : ℂ) / (d : ℂ)) • (1 : CMat d)) else offSym i j

def pairSandwichTerm (M : CMat d) (S A : CMat d) : CMat d :=
  ((1 : ℂ) / 4) • (S * M * S + A * M * A)

theorem diagonalCentered_sandwich (M : CMat d) :
    (∑ i, pairSandwichTerm M
      (2 • (E i i - ((1 : ℂ) / (d : ℂ)) • (1 : CMat d))) (0 : CMat d)) =
      diagonalPart M - ((1 : ℂ) / (d : ℂ)) • M := by
  classical
  let c : ℂ := (1 : ℂ) / (d : ℂ)
  let D : Fin d → CMat d := fun i => E i i - c • (1 : CMat d)
  have hterm (i : Fin d) : pairSandwichTerm M (2 • D i) 0 = D i * M * D i := by
    simp only [pairSandwichTerm, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    module
  rw [show (∑ i, pairSandwichTerm M (2 • D i) 0) = ∑ i, D i * M * D i by
    apply sum_congr rfl; intro i _; exact hterm i]
  have hsumE : (∑ i, E i i) = (1 : CMat d) := by
    ext a b
    by_cases h : a = b <;> simp [E, Matrix.single_apply, Matrix.one_apply, h]
  have hExpand (i : Fin d) :
      D i * M * D i = E i i * M * E i i - c • (E i i * M) - c • (M * E i i) + (c * c) • M := by
    dsimp [D]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    module
  simp_rw [hExpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [diagonalUnit_sandwich]
  simp_rw [← Finset.smul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsumE]
  simp only [Matrix.one_mul, Matrix.mul_one]
  have hconst : (∑ i : Fin d, M) = (d : ℂ) • M := by
    calc
      (∑ i : Fin d, M) = (Fintype.card (Fin d) : ℕ) • M := by simp
      _ = (d : ℂ) • M := by
        rw [Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [hconst]
  have hscalar : (c * c) * (d : ℂ) = c := by
    by_cases hd : d = 0
    · simp [c, hd]
    · dsimp [c]
      field_simp [Nat.cast_ne_zero.mpr hd]
  simp only [smul_smul]
  rw [hscalar]
  module

theorem centeredPair_sandwich (M : CMat d) :
    (∑ i, ∑ j, pairSandwichTerm M (centeredSym i j) (offSkew i j)) =
      (tr M) • (1 : CMat d) - ((1 : ℂ) / (d : ℂ)) • M := by
  classical
  let raw : Fin d → Fin d → CMat d := fun i j =>
    pairSandwichTerm M (offSym i j) (offSkew i j)
  let cen : Fin d → Fin d → CMat d := fun i j =>
    pairSandwichTerm M (centeredSym i j) (offSkew i j)
  have hOff : (∑ i, ∑ j, if i = j then 0 else cen i j) =
      ∑ i, ∑ j, if i = j then 0 else raw i j := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : i = j
    · simp [h]
    · simp [h, cen, raw, centeredSym]
  have hRawDiag : (∑ i, raw i i) = diagonalPart M := by
    calc
      (∑ i, raw i i) = ∑ i, E i i * M * E i i := by
        apply sum_congr rfl
        intro i _
        dsimp [raw, pairSandwichTerm]
        have hDiag : offSym i i * M * offSym i i + offSkew i i * M * offSkew i i =
            (4 : ℂ) • (E i i * M * E i i) := by
          rw [offPair_sandwich]
          module
        rw [hDiag]
        simp only [smul_smul]
        norm_num
      _ = diagonalPart M := diagonalUnit_sandwich M
  have hCenDiag : (∑ i, cen i i) =
      diagonalPart M - ((1 : ℂ) / (d : ℂ)) • M := by
    simpa [cen, centeredSym, pairSandwichTerm, offSkew] using
      (diagonalCentered_sandwich M)
  rw [sum_pair_diagonal_off cen, hCenDiag, hOff]
  have hRawSplit : (∑ i, ∑ j, raw i j) =
      (∑ i, raw i i) + ∑ i, ∑ j, if i = j then 0 else raw i j :=
    sum_pair_diagonal_off raw
  have hRawFull : (∑ i, ∑ j, raw i j) = (tr M) • (1 : CMat d) := by
    simpa [raw, pairSandwichTerm] using fullPair_sandwich M
  have hFinal : diagonalPart M +
      (∑ i, ∑ j, if i = j then 0 else raw i j) = (tr M) • (1 : CMat d) := by
    rw [← hRawDiag, ← hRawSplit, hRawFull]
  calc
    diagonalPart M - ((1 : ℂ) / (d : ℂ)) • M +
        (∑ i, ∑ j, if i = j then 0 else raw i j) =
        (diagonalPart M + ∑ i, ∑ j, if i = j then 0 else raw i j) -
          ((1 : ℂ) / (d : ℂ)) • M := by module
    _ = (tr M) • (1 : CMat d) - ((1 : ℂ) / (d : ℂ)) • M := by rw [hFinal]

end Xyeorexa.HermitianAlgebra
