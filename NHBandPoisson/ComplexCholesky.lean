module

public import NHBandPoisson.OrderedSchurBasis
public import NHBandPoisson.DeterminantPositivity
public import Mathlib.Analysis.Matrix.Order

/-! The positive-diagonal triangular Gram factor of a positive-definite complex matrix. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [LinearOrder I]

def IsComplexCholeskyFactor (A T : Matrix I I ℂ) : Prop :=
  T.IsUpperTriangular ∧ (∀ i, 0 < T i i) ∧ Tᴴ*T = A

theorem IsComplexCholeskyFactor.det_ne_zero {A T : Matrix I I ℂ}
    (h : IsComplexCholeskyFactor A T) : T.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular h.1]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (h.2.1 i).ne')

private theorem exists_upper_gram_with_positive_diagonal (A : Matrix I I ℂ) (hA : A.PosDef)
    [LocallyFiniteOrderBot I] :
    ∃ T, IsComplexCholeskyFactor A T := by
  obtain ⟨G,hG⟩ := exists_gram_of_posSemidef A hA.posSemidef
  have hg : Gᴴ.det ≠ 0 := by
    have h := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    rw [hG,Matrix.det_mul] at h
    exact (isUnit_of_mul_isUnit_right h).ne_zero
  obtain ⟨U,T,hUT,hT,hDet⟩ := exists_unitary_upper_factor Gᴴ hg
  have hGram : Tᴴ*T = A := by
    calc
      _ = Tᴴ*(U.valᴴ*U.val)*T := by rw [complexUnitary_conjTranspose_mul,Matrix.mul_one]
      _ = (U.val*T)ᴴ*(U.val*T) := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hUT,Matrix.conjTranspose_conjTranspose,← hG]
  have hDiag (i : I) : T i i ≠ 0 := by
    intro hz
    apply hDet
    rw [Matrix.det_of_isUpperTriangular hT]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz
  let d (i : I) := conj (T i i) / (‖T i i‖ : ℂ)
  let D : Matrix I I ℂ := Matrix.diagonal d
  have hDT : (D*T).IsUpperTriangular := by
    intro i j hij
    rw [Matrix.diagonal_mul, hT hij,mul_zero]
  have hD (i : I) : d i * T i i = (‖T i i‖ : ℂ) := by
    have hm : (‖T i i‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (hDiag i))
    unfold d
    rw [div_mul_eq_mul_div,mul_comm (conj (T i i)),Complex.mul_conj',← Complex.ofReal_pow,
      sq,Complex.ofReal_mul,mul_div_cancel_right₀ _ hm]
  have hdU : Dᴴ*D = 1 := by
    unfold D
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
      change conj (d i) * d i = 1
      have hdn : ‖d i‖ = 1 := by
        unfold d
        rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr (hDiag i))]
      rw [mul_comm,Complex.mul_conj',← Complex.ofReal_pow,hdn]
      norm_num
    · simp [hij]
  refine ⟨D*T,hDT,fun i ↦ ?_,?_⟩
  · rw [Matrix.diagonal_mul,hD]
    exact Complex.pos_iff.mpr ⟨norm_pos_iff.mpr (hDiag i),rfl⟩
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ D T,hdU,Matrix.one_mul,hGram]

theorem IsComplexCholeskyFactor.unique {A B C : Matrix I I ℂ}
    (hB : IsComplexCholeskyFactor A B) (hC : IsComplexCholeskyFactor A C) :
    B = C := by
  let D := C*B⁻¹
  have hU : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_ne_zero
  have hMult : D*B = C := by
    unfold D
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hU,Matrix.mul_one]
  have hD : D.IsUpperTriangular := hC.1.mul (upperTriangular_nonsing_inv B hB.1)
  have hDU : Dᴴ*D = 1 := by
    unfold D
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Cᴴ C B⁻¹,
      hC.2.2,← hB.2.2,Matrix.mul_assoc Bᴴ B,Matrix.mul_nonsing_inv _ hU,
      Matrix.mul_one,Matrix.conjTranspose_nonsing_inv,
      Matrix.nonsing_inv_mul _ (by rw [Matrix.det_conjTranspose]; exact hU.star)]
  have hD' : Dᴴ.IsUpperTriangular := by
    rw [← Matrix.inv_eq_left_inv hDU]
    exact upperTriangular_nonsing_inv D hD
  have hDoff (i j : I) (hij : i ≠ j) : D i j = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · have hh := hD' h
      change star (D i j) = 0 at hh
      exact star_eq_zero.mp hh
    · exact hD h
  have hDpos (i : I) : 0 < D i i := by
    have hh := congrArg (fun M : Matrix I I ℂ ↦ M i i) hMult
    rw [upperTriangular_mul_apply_diag D B hD hB.1] at hh
    have hEq : D i i = C i i / B i i := (eq_div_iff (hB.2.1 i).ne').mpr hh
    have hBr := Complex.pos_iff.mp (hB.2.1 i)
    have hCr := Complex.pos_iff.mp (hC.2.1 i)
    have hb : B i i = ((B i i).re : ℂ) := Complex.ext rfl hBr.2.symm
    have hc : C i i = ((C i i).re : ℂ) := Complex.ext rfl hCr.2.symm
    rw [hEq,hb,hc,← Complex.ofReal_div]
    exact Complex.pos_iff.mpr ⟨div_pos hCr.1 hBr.1,rfl⟩
  have hDiag : D = Matrix.diagonal (fun i ↦ D i i) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij,hDoff i j hij]
  have hDone : D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      have he := congrArg (fun M : Matrix I I ℂ ↦ M i i) hDU
      conv_lhs at he => rw [hDiag]
      simp only [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq] at he
      have hp := Complex.pos_iff.mp (hDpos i)
      have hz : D i i = ((D i i).re : ℂ) := Complex.ext rfl hp.2.symm
      change conj (D i i) * D i i = (1 : ℂ) at he
      rw [mul_comm,Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_one,Complex.ofReal_inj,
        hz,Complex.norm_real,Real.norm_of_nonneg hp.1.le] at he
      rw [hz,Matrix.one_apply_eq]
      exact_mod_cast (show (D i i).re = 1 by nlinarith only [he,hp.1])
    · exact (hDoff i j hij).trans (Matrix.one_apply_ne hij).symm
  rwa [hDone,Matrix.one_mul] at hMult

theorem existsUnique_complexCholeskyFactor [LocallyFiniteOrderBot I]
    (A : Matrix I I ℂ) (hA : A.PosDef) : ∃! T, IsComplexCholeskyFactor A T := by
  obtain ⟨T,hT⟩ := exists_upper_gram_with_positive_diagonal A hA
  exact ⟨T,hT,fun _ h ↦ h.unique hT⟩

end NHBandPoisson
