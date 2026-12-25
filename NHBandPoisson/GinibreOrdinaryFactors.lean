module

public import NHBandPoisson.GinibreDualityFlavorMatrices

/-! Splitting the finite dual determinant into special coordinates and independent spatial diagonal blocks. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate BigOperators

namespace NHBandPoisson

variable {S P O : Type*} [Fintype S] [DecidableEq S] [DecidableEq P] [DecidableEq O]
variable {k : ℕ}
local notation "F" => Fin k ⊕ Fin k

/-- The flavor matrix on one ordinary spatial coordinate. -/
def ginibreOrdinaryCoordinateMatrix
    (z : Fin k → ℂ) (w : S → ℂ) (i : S) (ξ : S × (Fin k × Fin k) → ℂ) :
    Matrix F F ℂ :=
  Matrix.fromBlocks (Matrix.diagonal z)
    (Matrix.of (fun a b ↦ -ξ (i,(a,b))))
    (Matrix.of (fun a b ↦ ∑ j : S, w j * conj (ξ (j,(b,a)))))
    (Matrix.diagonal (fun a ↦ conj (z a)))

private def ginibreFlavorCoordinateSplit (P O : Type*) (k : ℕ) :
    GinibreFlavorIndex (P ⊕ O) k ≃ GinibreFlavorIndex P k ⊕ ((Fin k ⊕ Fin k) × O) where
  toFun
    | .inl (.inl p,a) => .inl (.inl (p,a))
    | .inl (.inr o,a) => .inr (.inl a,o)
    | .inr (.inl p,a) => .inl (.inr (p,a))
    | .inr (.inr o,a) => .inr (.inr a,o)
  invFun
    | .inl (.inl (p,a)) => .inl (.inl p,a)
    | .inl (.inr (p,a)) => .inr (.inl p,a)
    | .inr (.inl a,o) => .inl (.inr o,a)
    | .inr (.inr a,o) => .inr (.inr o,a)
  left_inv := by
    rintro (⟨p,a⟩|⟨p,a⟩) <;> cases p <;> rfl
  right_inv := by
    rintro ((⟨p,a⟩|⟨p,a⟩)|⟨(a|a),o⟩) <;> rfl

set_option maxHeartbeats 1800000 in
private theorem ginibreFlavorCoordinateSplit_submatrix
    (D : Matrix P P ℂ) (E B : S → Matrix P P ℂ)
    (b : O → S) (w : S → O → ℂ) (z : Fin k → ℂ)
    (ξ : S × (Fin k × Fin k) → ℂ) :
    (ginibreDualityFlavorCovarianceMatrix (Matrix.fromBlocks D 0 0 (0 : Matrix O O ℂ)) z
      (fun i ↦ Matrix.fromBlocks (E i) 0 0 (Matrix.diagonal (fun o ↦ if b o = i then 1 else 0)))
      (fun i ↦ Matrix.fromBlocks (B i) 0 0 (Matrix.diagonal (w i))) ξ).submatrix
        (ginibreFlavorCoordinateSplit P O k).symm (ginibreFlavorCoordinateSplit P O k).symm =
      Matrix.fromBlocks (ginibreDualityFlavorCovarianceMatrix D z E B ξ) 0 0
        (Matrix.blockDiagonal (fun o ↦ ginibreOrdinaryCoordinateMatrix z (fun i ↦ w i o) (b o) ξ)) := by
  ext p q
  rcases p with (⟨p,a⟩|⟨p,a⟩)|⟨(a|a),o⟩ <;>
    rcases q with (⟨q,b'⟩|⟨q,b'⟩)|⟨(b'|b'),o'⟩
  all_goals
    simp only [Matrix.submatrix_apply,ginibreFlavorCoordinateSplit,Equiv.coe_fn_symm_mk,
      ginibreDualityFlavorCovarianceMatrix,ginibreOrdinaryCoordinateMatrix,Matrix.blockDiagonal_apply,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂,Matrix.of_apply, Matrix.conjTranspose_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.zero_apply,
      Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,ite_false,
      mul_zero,zero_mul,sub_zero,Finset.sum_const_zero,neg_zero,star_zero]
  all_goals
    try simp only [if_same,mul_zero,zero_mul,Finset.sum_const_zero,neg_zero,star_zero]
  all_goals
    try rfl
  all_goals
    try
      by_cases h : o = o'
      · subst o'
        simp [Matrix.diagonal_apply,ite_mul,Finset.sum_ite_eq]
      · simp [h,Ne.symm h]
  all_goals split_ifs <;> rfl

/-- Exact factorization of the dual matrix when the ordinary coordinates have diagonal
covariances and zero mean. -/
theorem det_ginibreDualityFlavorCovarianceMatrix_ordinarySpecial
    [Fintype P] [Fintype O]
    (D : Matrix P P ℂ) (E B : S → Matrix P P ℂ)
    (b : O → S) (w : S → O → ℂ) (z : Fin k → ℂ)
    (ξ : S × (Fin k × Fin k) → ℂ) :
    (ginibreDualityFlavorCovarianceMatrix (Matrix.fromBlocks D 0 0 (0 : Matrix O O ℂ)) z
      (fun i ↦ Matrix.fromBlocks (E i) 0 0 (Matrix.diagonal (fun o ↦ if b o = i then 1 else 0)))
      (fun i ↦ Matrix.fromBlocks (B i) 0 0 (Matrix.diagonal (w i))) ξ).det =
      (ginibreDualityFlavorCovarianceMatrix D z E B ξ).det *
        ∏ o : O, (ginibreOrdinaryCoordinateMatrix z (fun i ↦ w i o) (b o) ξ).det := by
  have h := congrArg Matrix.det (ginibreFlavorCoordinateSplit_submatrix D E B b w z ξ)
  rwa [Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_blockDiagonal] at h

omit [DecidableEq S] in
theorem prod_ginibreOrdinaryCoordinateMatrix_blockPower {n : ℕ}
    (z : Fin k → ℂ) (w : S → S → ℂ) (ξ : S × (Fin k × Fin k) → ℂ) :
    (∏ o : S × Fin n, (ginibreOrdinaryCoordinateMatrix z (fun j ↦ w j o.1) o.1 ξ).det) =
      ∏ i : S, (ginibreOrdinaryCoordinateMatrix z (fun j ↦ w j i) i ξ).det^n := by
  simp only [Fintype.prod_prod_type,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end NHBandPoisson
