module

public import NHBandPoisson.DeterminantMoment

/-! The off-diagonal terms in an omitted-direction cofactor average
cancel under independent coordinate sign changes. -/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def coordinateSign (s : I → Bool) (i : I) : ℝ := if s i then -1 else 1

def flipCoordinateSign (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun s j := if j=i then !s j else s j
  invFun s j := if j=i then !s j else s j
  left_inv s := by funext j; by_cases h : j=i <;> simp [h]
  right_inv s := by funext j; by_cases h : j=i <;> simp [h]

omit [Fintype I] [DecidableEq I] in
theorem coordinateSign_sq (s : I → Bool) (i : I) : coordinateSign s i ^ 2 = 1 := by
  unfold coordinateSign
  split <;> norm_num

omit [Fintype I] in
theorem coordinateSign_flip_same (s : I → Bool) (i : I) :
    coordinateSign (flipCoordinateSign i s) i = -coordinateSign s i := by
  cases h : s i <;> simp [coordinateSign, flipCoordinateSign, h]

omit [Fintype I] in
theorem coordinateSign_flip_other (s : I → Bool) {i j : I} (h : j ≠ i) :
    coordinateSign (flipCoordinateSign i s) j = coordinateSign s j := by
  simp [coordinateSign, flipCoordinateSign, h]

/-- Orthogonality of the coordinate sign characters on the finite sign group. -/
theorem sum_coordinateSign_mul (i j : I) :
    (∑ s : I → Bool, coordinateSign s i * coordinateSign s j) =
      if i=j then (Fintype.card (I → Bool) : ℝ) else 0 := by
  by_cases h : i=j
  · subst j
    simp only [ite_true, ← pow_two, coordinateSign_sq, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right h]
    have he := (flipCoordinateSign i).sum_comp (fun s ↦ coordinateSign s i * coordinateSign s j)
    simp_rw [coordinateSign_flip_same, coordinateSign_flip_other _ (Ne.symm h), neg_mul,
      Finset.sum_neg_distrib] at he
    linarith only [he]

/-- Exact finite phase cancellation for arbitrary complex row cofactors.
The finite sign group already cancels every cross term. -/
theorem sum_sign_norm_sum_sq (a : I → ℂ) :
    (∑ s : I → Bool, ‖∑ i, (coordinateSign s i : ℂ) * a i‖^2) =
      (Fintype.card (I → Bool) : ℝ) * ∑ i, ‖a i‖^2 := by
  have hA (s : I → Bool) : ((‖∑ i, (coordinateSign s i : ℂ) * a i‖^2 : ℝ) : ℂ) =
      ∑ i, ∑ j, ((coordinateSign s i * coordinateSign s j : ℝ) : ℂ) * (a i * conj (a j)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hM (i j : I) :
      (∑ s : I → Bool, ((coordinateSign s i * coordinateSign s j : ℝ) : ℂ)) =
        if i=j then (Fintype.card (I → Bool) : ℂ) else 0 := by
    rw [← Complex.ofReal_sum, sum_coordinateSign_mul]
    by_cases h : i = j <;> simp [h]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [hA]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hM, ite_mul, zero_mul]
  simp [Complex.mul_conj']

/-- Phase averaging for a linear combination of omitted-row cofactors
with the conjugate coordinates of the omitted direction as coefficients. -/
theorem sum_omittedDirectionSign_norm_sq (o a : I → ℂ) :
    (∑ s : I → Bool, ‖∑ i, (coordinateSign s i : ℂ) * conj (o i) * a i‖^2) =
      (Fintype.card (I → Bool) : ℝ) * ∑ i, ‖o i‖^2 * ‖a i‖^2 := by
  simpa only [mul_assoc, norm_mul, Complex.norm_conj, mul_pow] using
    sum_sign_norm_sum_sq (fun i ↦ conj (o i) * a i)

end NHBandPoisson
