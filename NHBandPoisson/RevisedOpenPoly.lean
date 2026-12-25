module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Coefficient estimates for the edge matrices in Appendix C. -/

@[expose] public noncomputable section

open MvPolynomial

namespace NHBandPoisson.ColumnPoly

variable {I E : Type*}

/-- Positivity in the monomial basis of the column variables. -/
def Nonneg (p : MvPolynomial I ℝ) : Prop := ∀ m, 0 ≤ p.coeff m

def Le (p q : MvPolynomial I ℝ) : Prop := ∀ m, p.coeff m ≤ q.coeff m

def AbsLe (p q : MvPolynomial I ℝ) : Prop := ∀ m, |p.coeff m| ≤ q.coeff m

variable {p q r s : MvPolynomial I ℝ}

theorem Nonneg.zero : Nonneg (0 : MvPolynomial I ℝ) := fun m ↦ by simp

theorem Nonneg.one : Nonneg (1 : MvPolynomial I ℝ) := by
  classical
  intro m
  rw [coeff_one]
  split <;> simp

theorem Nonneg.const {a : ℝ} (h : 0 ≤ a) : Nonneg (C a : MvPolynomial I ℝ) := by
  classical
  intro m
  rw [coeff_C]
  split <;> simp [h]

theorem Nonneg.var (i : I) : Nonneg (X i : MvPolynomial I ℝ) := by
  classical
  intro m
  rw [coeff_X]
  split <;> simp

theorem Nonneg.add (hp : Nonneg p) (hq : Nonneg q) : Nonneg (p + q) := by
  intro m
  simpa using add_nonneg (hp m) (hq m)

theorem Nonneg.mul (hp : Nonneg p) (hq : Nonneg q) : Nonneg (p * q) := by
  classical
  intro m
  rw [coeff_mul]
  exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (hp d.1) (hq d.2)

theorem Nonneg.sum {t : Finset E} {f : E → MvPolynomial I ℝ}
    (h : ∀ i ∈ t, Nonneg (f i)) : Nonneg (∑ i ∈ t, f i) := by
  intro m
  rw [coeff_sum]
  exact Finset.sum_nonneg fun i hi ↦ h i hi m

theorem Nonneg.of_mul_const {a : ℝ} (h : Nonneg (p * C a)) (ha : 0 < a) : Nonneg p := by
  intro m
  have hm := h m
  rw [mul_comm, coeff_C_mul] at hm
  exact nonneg_of_mul_nonneg_right hm ha

theorem Le.refl (p : MvPolynomial I ℝ) : Le p p := fun _ ↦ le_rfl

theorem Le.trans (hp : Le p q) (hq : Le q r) : Le p r := fun m ↦ (hp m).trans (hq m)

theorem Le.add (hp : Le p q) (hq : Le r s) : Le (p + r) (q + s) := by
  intro m
  simpa using add_le_add (hp m) (hq m)

theorem Le.mul_left (hp : Le p q) (hr : Nonneg r) : Le (r * p) (r * q) := by
  classical
  intro m
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (hp d.2) (hr d.1)

theorem Le.mul_right (hp : Le p q) (hr : Nonneg r) : Le (p * r) (q * r) := by
  simpa only [mul_comm r] using hp.mul_left hr

theorem Le.sum {t : Finset E} {f g : E → MvPolynomial I ℝ}
    (h : ∀ i ∈ t, Le (f i) (g i)) : Le (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  intro m
  rw [coeff_sum, coeff_sum]
  exact Finset.sum_le_sum fun i hi ↦ h i hi m

theorem Le.of_sub (h : Nonneg (q - p)) : Le p q := by
  intro m
  simpa using h m

theorem Nonneg.mono (hp : Nonneg p) (hpq : Le p q) : Nonneg q :=
  fun m ↦ (hp m).trans (hpq m)

theorem AbsLe.of_nonneg (hp : Nonneg p) : AbsLe p p := fun m ↦ (abs_of_nonneg (hp m)).le

theorem AbsLe.trans (hp : AbsLe p q) (hq : Le q r) : AbsLe p r :=
  fun m ↦ (hp m).trans (hq m)

theorem AbsLe.mul (hp : AbsLe p q) (hr : AbsLe r s) : AbsLe (p * r) (q * s) := by
  classical
  intro m
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (hp d.1) (hr d.2) (abs_nonneg _) ((abs_nonneg _).trans (hp _))

theorem AbsLe.sum {t : Finset E} {f g : E → MvPolynomial I ℝ}
    (h : ∀ i ∈ t, AbsLe (f i) (g i)) : AbsLe (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  intro m
  rw [coeff_sum, coeff_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ h i hi m)

end NHBandPoisson.ColumnPoly
