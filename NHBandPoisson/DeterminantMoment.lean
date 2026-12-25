module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-! Determinant moments of matrices with independent rows. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The squared determinant as a multilinear function of the row second moments. -/
noncomputable def determinantMoment (M : I → Matrix I I ℂ) : ℂ :=
  ∑ σ : Equiv.Perm I, ∑ τ : Equiv.Perm I,
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * conj ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      ∏ i, M i (σ i) (τ i)

/-- A deterministic row is represented by its rank-one second moment. -/
theorem ofReal_norm_det_sq_eq (A : Matrix I I ℂ) :
    ((‖A.det‖ ^ 2 : ℝ) : ℂ) =
      determinantMoment (fun i ↦ Matrix.of fun j k ↦ A i j * conj (A i k)) := by
  let ε (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)
  have hA : A.det = ∑ σ : Equiv.Perm I, ε σ * ∏ i, A i (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  rw [Complex.ofReal_pow, ← Complex.mul_conj', hA, map_sum, Finset.sum_mul]
  unfold determinantMoment
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_mul, map_prod]
  simp only [Matrix.of_apply, Finset.prod_mul_distrib]
  dsimp only [ε]
  ring

/-- Each independent row contributes only its own second-moment matrix to the
expected squared determinant. -/
theorem integral_norm_det_sq_eq_determinantMoment {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    (row : ∀ i, Ω i → I → ℂ)
    (h : ∀ i j k, Integrable (fun x ↦ row i x j * conj (row i x k)) (μ i)) :
    (∫ x : ∀ i, Ω i, ((‖Matrix.det (Matrix.of (fun i j ↦ row i (x i) j))‖ ^ 2 : ℝ) : ℂ)
      ∂Measure.pi μ) =
    determinantMoment (fun i ↦ Matrix.of fun j k ↦ ∫ x, row i x j * conj (row i x k) ∂μ i) := by
  let ε (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)
  let P (σ τ : Equiv.Perm I) (x : ∀ i, Ω i) :=
    ∏ i, row i (x i) (σ i) * conj (row i (x i) (τ i))
  have hP (σ τ : Equiv.Perm I) : Integrable (P σ τ) (Measure.pi μ) :=
    Integrable.fintype_prod_dep (fun i ↦ h i (σ i) (τ i))
  let Q (σ τ : Equiv.Perm I) (x : ∀ i, Ω i) := ε σ * conj (ε τ) * P σ τ x
  have hQ (σ τ : Equiv.Perm I) : Integrable (Q σ τ) (Measure.pi μ) :=
    (hP σ τ).const_mul _
  simp_rw [ofReal_norm_det_sq_eq, determinantMoment, Matrix.of_apply]
  change (∫ x, ∑ σ : Equiv.Perm I, ∑ τ : Equiv.Perm I, Q σ τ x ∂Measure.pi μ) = _
  rw [integral_finsetSum _ (fun σ _ ↦ integrable_finsetSum _ (fun τ _ ↦ hQ σ τ))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_finsetSum _ (fun τ _ ↦ hQ σ τ)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  unfold Q P
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (fun i x ↦ row i x (σ i) * conj (row i x (τ i)))]

theorem integrable_norm_det_sq_of_integrable_rowMoments {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    (row : ∀ i, Ω i → I → ℂ)
    (h : ∀ i j k, Integrable (fun x ↦ row i x j * conj (row i x k)) (μ i)) :
    Integrable (fun (x : ∀ i, Ω i) ↦ ‖Matrix.det (Matrix.of (fun i j ↦ row i (x i) j))‖ ^ 2)
      (Measure.pi μ) := by
  have hI : Integrable (fun (x : ∀ i, Ω i) ↦ ((‖Matrix.det
      (Matrix.of (fun i j ↦ row i (x i) j))‖ ^ 2 : ℝ) : ℂ)) (Measure.pi μ) := by
    simp_rw [ofReal_norm_det_sq_eq, determinantMoment, Matrix.of_apply]
    refine integrable_finsetSum _ (fun σ _ ↦ integrable_finsetSum _ (fun τ _ ↦ ?_))
    exact (Integrable.fintype_prod_dep (fun i ↦ h i (σ i) (τ i))).const_mul _
  simpa only [show ∀ x : ℝ, RCLike.re (x : ℂ) = x from Complex.ofReal_re] using hI.re

theorem prod_updated_row_moment (M : I → Matrix I I ℂ) (i : I)
    (A : Matrix I I ℂ) (σ τ : Equiv.Perm I) :
    (∏ j, Function.update M i A j (σ j) (τ j)) =
      A (σ i) (τ i) * ∏ j ∈ Finset.univ.erase i, M j (σ j) (τ j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The mixed determinant is additive in the second moment of any one row. -/
theorem determinantMoment_update_add (M : I → Matrix I I ℂ) (i : I) (A B : Matrix I I ℂ) :
    determinantMoment (Function.update M i (A + B)) =
      determinantMoment (Function.update M i A) + determinantMoment (Function.update M i B) := by
  simp only [determinantMoment, prod_updated_row_moment, Matrix.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]

/-- The mixed determinant is homogeneous in the second moment of any one row. -/
theorem determinantMoment_update_smul (M : I → Matrix I I ℂ) (i : I)
    (a : ℂ) (A : Matrix I I ℂ) :
    determinantMoment (Function.update M i (a • A)) = a * determinantMoment (Function.update M i A) := by
  simp only [determinantMoment, prod_updated_row_moment, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  ring

private theorem prod_swap_columns_of_repeated_rankOne (M : I → Matrix I I ℂ)
    (i j : I) (hij : i ≠ j) (a b : I → ℂ)
    (hi : M i = Matrix.vecMulVec a b) (hj : M j = Matrix.vecMulVec a b)
    (σ τ : Equiv.Perm I) :
    (∏ k, M k ((σ * Equiv.swap i j) k) (τ k)) = ∏ k, M k (σ k) (τ k) := by
  let f (k : I) := M k ((σ * Equiv.swap i j) k) (τ k)
  let g (k : I) := M k (σ k) (τ k)
  have hj' : j ∈ (Finset.univ : Finset I).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  change (∏ k, f k) = ∏ k, g k
  have hrest :
      (∏ k ∈ ((Finset.univ : Finset I).erase i).erase j, f k) =
        ∏ k ∈ ((Finset.univ : Finset I).erase i).erase j, g k := by
    apply Finset.prod_congr rfl
    intro k hk
    have hkj := Finset.ne_of_mem_erase hk
    have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp only [f, g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ g (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ f hj', ← Finset.mul_prod_erase _ g hj', hrest]
  simp only [f, g, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hi, hj,
    Matrix.vecMulVec_apply]
  ring

/-- Two copies of the same rank-one second moment force a zero mixed determinant. -/
theorem determinantMoment_eq_zero_of_repeated_rankOne (M : I → Matrix I I ℂ)
    (i j : I) (hij : i ≠ j) (a b : I → ℂ)
    (hi : M i = Matrix.vecMulVec a b) (hj : M j = Matrix.vecMulVec a b) :
    determinantMoment M = 0 := by
  let ε (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)
  let P (σ τ : Equiv.Perm I) := ε σ * conj (ε τ) * ∏ k, M k (σ k) (τ k)
  let s := Equiv.swap i j
  have he (σ : Equiv.Perm I) : ε (σ * s) = -ε σ := by
    unfold ε
    simp [map_mul, s, Equiv.Perm.sign_swap hij]
  have hP (σ τ : Equiv.Perm I) : P (σ * s) τ = -P σ τ := by
    change ε (σ * s) * conj (ε τ) * (∏ k, M k ((σ * s) k) (τ k)) = _
    rw [he, prod_swap_columns_of_repeated_rankOne M i j hij a b hi hj]
    simp only [P, neg_mul]
  change (∑ σ : Equiv.Perm I, ∑ τ : Equiv.Perm I, P σ τ) = 0
  have h := Equiv.sum_comp (Equiv.mulRight s) (fun σ ↦ ∑ τ : Equiv.Perm I, P σ τ)
  change (∑ σ : Equiv.Perm I, ∑ τ : Equiv.Perm I, P (σ * s) τ) = _ at h
  simp_rw [hP, Finset.sum_neg_distrib] at h
  linear_combination -(1 / 2 : ℂ) * h

end NHBandPoisson
