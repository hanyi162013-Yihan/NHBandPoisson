module

public import NHBandPoisson.RevisedCoreGaussianBoundary
public import NHBandPoisson.DeterminantPositivity
public import Mathlib.Analysis.Matrix.PosDef

/-! A common basis for the two local restrictions of the interior solution
space. Only the sum of their Gram matrices must be nonsingular. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ

def revisedCoreGram (V : Fin 2 → M) : M :=
  (V 0)ᴴ * V 0 + (V 1)ᴴ * V 1

omit [DecidableEq J] in
theorem revisedCoreGram_mul (V : Fin 2 → M) (T : M) :
    revisedCoreGram (fun b ↦ V b * T) = Tᴴ * revisedCoreGram V * T := by
  simp only [revisedCoreGram,conjTranspose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

omit [DecidableEq J] in
theorem revisedCoreGram_pos (V : Fin 2 → M) : (revisedCoreGram V).PosSemidef :=
  (Matrix.posSemidef_conjTranspose_mul_self _).add
    (Matrix.posSemidef_conjTranspose_mul_self _)

theorem revisedCoreGram_normalize (V : Fin 2 → M) (hV : IsUnit (revisedCoreGram V).det) :
    ∃ T : M, Tᴴ * revisedCoreGram V * T = 1 ∧ T * Tᴴ = (revisedCoreGram V)⁻¹ := by
  obtain ⟨A,hA⟩ := exists_gram_of_posSemidef _ (revisedCoreGram_pos V)
  rw [hA,Matrix.det_mul] at hV
  have hu := isUnit_of_mul_isUnit_left hV
  refine ⟨A⁻¹ᴴ, ?_, ?_⟩
  · rw [conjTranspose_conjTranspose,hA,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mul,← conjTranspose_mul,Matrix.nonsing_inv_mul _ hu,conjTranspose_one]
  · rw [conjTranspose_conjTranspose,hA,Matrix.mul_inv_rev,Matrix.conjTranspose_nonsing_inv]

theorem revisedCoreGram_diagonalize (V : Fin 2 → M) (hV : IsUnit (revisedCoreGram V).det) :
    ∃ T : M, revisedCoreGram (fun b ↦ V b * T) = 1 ∧ T * Tᴴ = (revisedCoreGram V)⁻¹ ∧
      ∀ b : Fin 2, ∀ i j : J, i ≠ j → ((V b * T)ᴴ * (V b * T)) i j = 0 := by
  obtain ⟨B,hB,hB'⟩ := revisedCoreGram_normalize V hV
  let C := V 0 * B
  let hH : (Cᴴ*C).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self C).isHermitian
  let U : ComplexUnitary J := hH.eigenvectorUnitary
  let T := B * U.val
  have hT : revisedCoreGram (fun b ↦ V b * T) = 1 := by
    rw [revisedCoreGram_mul]
    unfold T
    rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ,
      ← Matrix.mul_assoc (Bᴴ * _),hB,Matrix.one_mul,complexUnitary_conjTranspose_mul]
  have hT' : T * Tᴴ = (revisedCoreGram V)⁻¹ := by
    unfold T
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.val,
      complexUnitary_mul_conjTranspose,Matrix.one_mul,hB']
  refine ⟨T,hT,hT',fun b i j hij ↦ ?_⟩
  have hL : ((V 0 * T)ᴴ * (V 0 * T)) i j = 0 := by
    have hD : U.valᴴ * (Cᴴ*C) * U.val =
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      simpa only [Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,U]
        using hH.conjStarAlgAut_star_eigenvectorUnitary
    have hm : V 0 * T = C * U.val := (Matrix.mul_assoc _ _ _).symm
    rw [hm,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U.valᴴ,hD,
      Matrix.diagonal_apply_ne _ hij]
  fin_cases b
  · exact hL
  · have he := congrArg (fun A : M ↦ A i j) hT
    simpa only [revisedCoreGram,Matrix.add_apply,hL,zero_add,Matrix.one_apply_ne hij] using! he

omit [DecidableEq J] in
theorem revisedCore_diag_gram (A : M) (i : J) :
    (Aᴴ * A) i i = ((∑ k, ‖A k i‖^2 : ℝ) : ℂ) := by
  rw [← sum_mul_conj_eq_norm_sq (fun k ↦ A k i)]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem revisedCoreGram_scales (V : Fin 2 → M) (hV : revisedCoreGram V = 1)
    (ho : ∀ b : Fin 2, ∀ i j : J, i ≠ j → ((V b)ᴴ * V b) i j = 0) :
    ∃ d : Fin 2 → J → ℂ, (∀ b j, ‖d b j‖ ≤ 1) ∧
      ∀ b, (V b)ᴴ * V b = (Matrix.diagonal (d b))ᴴ * Matrix.diagonal (d b) := by
  let s (b : Fin 2) (j : J) := ∑ k, ‖V b k j‖^2
  have hs (b : Fin 2) (j : J) : 0 ≤ s b j := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have he (j : J) : s 0 j + s 1 j = 1 := by
    apply Complex.ofReal_injective
    have h := congrArg (fun A : M ↦ A j j) hV
    simpa only [s,revisedCoreGram,Matrix.add_apply,revisedCore_diag_gram,Matrix.one_apply_eq,
      Complex.ofReal_add,Complex.ofReal_one] using h
  let d (b : Fin 2) (j : J) : ℂ := Real.sqrt (s b j)
  refine ⟨d,fun b j ↦ ?_,fun b ↦ ?_⟩
  · rw [show d b j = (Real.sqrt (s b j):ℂ) from rfl,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    fin_cases b
    · exact (le_add_of_nonneg_right (hs 1 j)).trans_eq (he j)
    · exact (le_add_of_nonneg_left (hs 0 j)).trans_eq (he j)
  · ext i j
    rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    by_cases hij : i = j
    · subst i
      rw [revisedCore_diag_gram,Matrix.diagonal_apply_eq]
      change (s b j:ℂ) = conj (Real.sqrt (s b j):ℂ) * (Real.sqrt (s b j):ℂ)
      rw [Complex.conj_ofReal,← Complex.ofReal_mul,← sq,Real.sq_sqrt (hs b j)]
    · rw [ho b i j hij,Matrix.diagonal_apply_ne _ (Ne.symm hij),star_zero,zero_mul]

end NHBandPoisson
