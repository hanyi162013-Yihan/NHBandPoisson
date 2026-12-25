module

public import NHBandPoisson.AllocationBijections
public import NHBandPoisson.DeterminantPositivity
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Appendix C.2. Extracting a coefficient of the determinant of a linear
combination gives the mixed discriminant divided by the factorial of each
row multiplicity. This works with arbitrary block labels and arbitrary
complex row moments. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open scoped ComplexConjugate ComplexOrder

namespace NHBandPoisson.RevisedRing

variable {I B R : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [CommRing R]

def rowDegree (r : I → B) : B →₀ ℕ := ∑ i, Finsupp.single (r i) 1

omit [DecidableEq I] [Fintype B] in
theorem rowDegree_apply (r : I → B) (b : B) :
    rowDegree r b = Fintype.card {i // r i = b} := by
  simp [rowDegree, Finsupp.finsetSum_apply,Finsupp.single_apply, Fintype.card_subtype]

def linearPencil (A : B → Matrix I I R) : Matrix I I (MvPolynomial B R) :=
  Matrix.of fun i j ↦ ∑ b, C (A b i j) * X b

def selectedRows (A : B → Matrix I I R) (r : I → B) : Matrix I I R :=
  Matrix.of fun i j ↦ A (r i) i j

omit [DecidableEq B] in
theorem linearPencil_det (A : B → Matrix I I R) :
    (linearPencil A).det =
      ∑ r : I → B, monomial (rowDegree r) (selectedRows A r).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply,linearPencil,Matrix.of_apply,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← Matrix.det_transpose, Matrix.det_apply', map_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [rowDegree, monomial_sum_index]
  simp only [map_mul,map_intCast,map_prod,selectedRows,Matrix.transpose_apply,
    Matrix.of_apply,prod_mul_distrib,X]
  ring

theorem linearPencil_coeff (A : B → Matrix I I R) (d : B →₀ ℕ) :
    (linearPencil A).det.coeff d =
      ∑ r : I → B with rowDegree r = d, (selectedRows A r).det := by
  rw [linearPencil_det, coeff_sum, sum_filter]
  simp only [coeff_monomial]

omit [Fintype B] [DecidableEq B] in
theorem determinantMoment_rows (A : B → Matrix I I ℂ) (r : I → B) :
    determinantMoment (A ∘ r) = ∑ σ : Equiv.Perm I, (selectedRows A (r ∘ σ.symm)).det := by
  unfold determinantMoment
  refine sum_congr rfl fun σ _ ↦ ?_
  let U := selectedRows A (r ∘ σ.symm)
  have h : (U.submatrix σ id).det = (Equiv.Perm.sign σ : ℤ) * U.det :=
    Matrix.det_permute _ _
  have he : (((Equiv.Perm.sign σ : ℤ) : ℂ)) * (U.submatrix σ id).det = U.det := by
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h' | h' <;> simp [h']
  change _ = U.det
  rw [← he,← Matrix.det_transpose,Matrix.det_apply',mul_sum]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp [U,selectedRows,mul_assoc]

private theorem count_relabel (r t : I → B) :
    #{σ : Equiv.Perm I | r ∘ σ.symm = t} =
      if rowDegree t = rowDegree r then ∏ b, (rowDegree r b).factorial else 0 := by
  have he : #{σ : Equiv.Perm I | r ∘ σ.symm = t} =
      Fintype.card (LabelPreservingEquiv r t) := by
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext σ
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro h i
      rw [← h, Function.comp_apply,Equiv.symm_apply_apply]
    · intro h
      funext i
      simpa using (h (σ.symm i)).symm
  rw [he]
  split
  · next h =>
    have hc (b : B) : Fintype.card {i // r i=b} = Fintype.card {i // t i=b} := by
      rw [← rowDegree_apply, ← rowDegree_apply, h]
    rw [card_labelPreservingEquiv r t hc]
    simp_rw [rowDegree_apply]
  · next h =>
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun σ ↦ h ?_⟩
    ext b
    rw [rowDegree_apply, rowDegree_apply]
    exact Fintype.card_congr (σ.val.subtypeEquiv (fun i ↦ by rw [σ.property i])).symm

/-- Mixed discriminant normalization in (C.5), before applying the
transverse multinomial factors. -/
theorem determinantMoment_eq_coeff (A : B → Matrix I I ℂ) (r : I → B) :
    determinantMoment (A ∘ r) =
      (∏ b, ((rowDegree r b).factorial : ℂ)) * (linearPencil A).det.coeff (rowDegree r) := by
  rw [determinantMoment_rows,linearPencil_coeff,
    ← Finset.sum_fiberwise_of_maps_to' (g := fun σ : Equiv.Perm I ↦ r ∘ σ.symm)
      (s := univ) (t := univ) (fun _ _ ↦ mem_univ _) (fun t ↦ (selectedRows A t).det)]
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [sum_const,count_relabel]
  split <;> simp [nsmul_eq_mul]


theorem linearPencil_coeff_zero (A : B → Matrix I I R) {d : B →₀ ℕ}
    (h : ¬ ∃ r : I → B, rowDegree r = d) : (linearPencil A).det.coeff d = 0 := by
  rw [linearPencil_coeff,filter_eq_empty_iff.mpr (fun r _ hr ↦ h ⟨r,hr⟩),sum_empty]

/-- The coefficient of a pencil of positive semidefinite forms is real
and nonnegative, including at impossible multiplicity vectors. -/
theorem linearPencil_coeff_nonneg (A : B → Matrix I I ℂ) (hA : ∀ b, (A b).PosSemidef)
    (d : B →₀ ℕ) : 0 ≤ ((linearPencil A).det.coeff d).re ∧
      ((linearPencil A).det.coeff d).im = 0 := by
  by_cases h : ∃ r : I → B, rowDegree r = d
  · obtain ⟨r,rfl⟩ := h
    have h₁ := determinantMoment_nonneg (A ∘ r) fun i ↦ hA (r i)
    have h₂ := determinantMoment_im_eq_zero (A ∘ r) fun i ↦ hA (r i)
    have hp : 0 < ∏ b, ((rowDegree r b).factorial : ℝ) :=
      prod_pos fun _ _ ↦ by positivity
    have prodC : (∏ b, ((rowDegree r b).factorial : ℂ)) =
        Complex.ofReal (∏ b, ((rowDegree r b).factorial : ℝ)) := by simp
    rw [determinantMoment_eq_coeff, prodC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h₁
    rw [determinantMoment_eq_coeff, prodC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h₂
    exact ⟨nonneg_of_mul_nonneg_right h₁ hp,(mul_eq_zero.mp h₂).resolve_left hp.ne'⟩
  · simp [linearPencil_coeff_zero A h]

end NHBandPoisson.RevisedRing
