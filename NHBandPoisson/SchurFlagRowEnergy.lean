module

public import NHBandPoisson.SchurFlagCovariance
public import NHBandPoisson.SchurFlagGaussianProjection

/-! The Schur constraint row covariance and the trace appearing in the
exponent of the flag density. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {R I K J : Type*} [Fintype R] [Fintype I] [Fintype K] [Fintype J]
  [DecidableEq R] [DecidableEq K]

/-- Restriction to the active coordinates of a row. -/
def flagActiveRows (e : I ↪ R) : Matrix I R ℂ :=
  (1 : Matrix R R ℂ).submatrix e id

omit [Fintype R] [Fintype I] in
@[simp] theorem flagActiveRows_apply (e : I ↪ R) (i : I) (r : R) :
    flagActiveRows e i r = if e i = r then 1 else 0 :=
  Matrix.one_apply

omit [Fintype I] [Fintype K] [DecidableEq K] in
theorem flagActiveRows_mul (e : I ↪ R) (V : Matrix R K ℂ) :
    flagActiveRows e * V = V.submatrix e id := by
  unfold flagActiveRows
  simpa only [Equiv.coe_refl,Equiv.refl_symm,Function.id_comp] using
    (Matrix.one_submatrix_mul (⇑e) (Equiv.refl R) V)

omit [Fintype R] [Fintype K] [DecidableEq K] in
theorem conjTranspose_mul_flagActiveRows (e : I ↪ R) :
    (flagActiveRows e)ᴴ * flagActiveRows e =
      Matrix.diagonal (fun r ↦ if r ∈ range e then (1 : ℂ) else 0) := by
  classical
  ext r s
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,flagActiveRows,Matrix.submatrix_apply,
    id_eq,Matrix.one_apply]
  by_cases h : r = s
  · subst s
    rw [Matrix.diagonal_apply_eq]
    by_cases hr : r ∈ range e
    · obtain ⟨i,rfl⟩ := hr
      rw [ite_eq_left (mem_range_self i),Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        have hji : e j ≠ e i := fun he ↦ hj (e.injective he)
        simp [hji]
      · simp
    · rw [ite_eq_right hr]
      apply Finset.sum_eq_zero
      intro i _
      have hi : e i ≠ r := fun he ↦ hr ⟨i,he⟩
      simp [hi]
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : e i = r
    · have hj : e i ≠ s := hi ▸ h
      simp [hj]
    · simp [hi]

/-- Complex linear action of one supported row on every column of the flag. -/
def flagRestrictedRowAction (e : I ↪ R) (V : Matrix R K ℂ) : Matrix K I ℂ :=
  (flagActiveRows e * V)ᵀ

omit [Fintype K] [DecidableEq K] in
theorem flagRestrictedRowAction_gram (e : I ↪ R) (V : Matrix R K ℂ) :
    let C := flagRestrictedRowAction e V
    C * Cᴴ = (flagConstraintCovariance ((flagActiveRows e)ᴴ * flagActiveRows e) V)ᵀ := by
  intro C
  let Y := flagActiveRows e * V
  have h : Yᵀ * (Yᵀ)ᴴ = (Yᴴ * Y)ᵀ := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      ← Matrix.transpose_mul]
  change Yᵀ * (Yᵀ)ᴴ = _
  rw [h]
  simp only [Y,flagConstraintCovariance,Matrix.conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq R] [DecidableEq K] in
theorem sum_row_quadratic_eq_trace (Y : Matrix R K ℂ) (B : Matrix K K ℂ) :
    ∑ r, (star (Y r) ⬝ᵥ (Bᵀ *ᵥ Y r)).re = ((Yᴴ * Y) * B).trace.re := by
  have hL (r : R) : star (Y r) ⬝ᵥ (Bᵀ *ᵥ Y r) =
      ∑ i, ∑ j, (conj (Y r i) * Y r j) * B j i := by
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Matrix.transpose_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change conj (Y r i) * (B j i * Y r j) = (conj (Y r i) * Y r j) * B j i
    ring
  change (∑ r, Complex.reCLM (star (Y r) ⬝ᵥ (Bᵀ *ᵥ Y r))) =
    Complex.reCLM (((Yᴴ * Y) * B).trace)
  rw [← map_sum]
  congr 1
  simp_rw [hL,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

/-- Summing the Gaussian row actions over a row block gives the trace
with the compressed row projection and constraint covariance. -/
theorem sum_schurFlagRowEnergy_eq_trace (e : I ↪ R) (f : J ↪ R)
    (V : Matrix R K ℂ) (A : Matrix K K ℂ) :
    let C := flagRestrictedRowAction e V
    let Y := flagActiveRows f * V * A
    let Cov := flagConstraintCovariance ((flagActiveRows e)ᴴ * flagActiveRows e) V
    let T := flagConstraintCovariance ((flagActiveRows f)ᴴ * flagActiveRows f) V
    ∑ r, (star (Y r) ⬝ᵥ ((C * Cᴴ)⁻¹ *ᵥ Y r)).re = (Aᴴ * T * A * Cov⁻¹).trace.re := by
  intro C Y Cov T
  have hCov : C * Cᴴ = Covᵀ := flagRestrictedRowAction_gram e V
  rw [hCov,← Matrix.transpose_nonsing_inv,sum_row_quadratic_eq_trace]
  simp only [Y,T,flagConstraintCovariance,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end NHBandPoisson
