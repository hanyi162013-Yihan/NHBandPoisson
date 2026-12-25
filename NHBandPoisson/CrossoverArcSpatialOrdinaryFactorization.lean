module

public import NHBandPoisson.GinibreOrdinaryFactors

/-! The ordinary coordinates still factor after a spatially varying
diagonal source is inserted. Each factor uses the source at its site. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {S P O : Type*} [Fintype S] [DecidableEq S] [DecidableEq P] [DecidableEq O]
variable {k : ℕ}

private def spatialOrdinaryCoordinateSplit (P O : Type*) (k : ℕ) :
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

set_option maxHeartbeats 2400000 in
private theorem spatialOrdinaryCoordinateSplit_submatrix
    (D : Matrix P P ℂ) (E B : S→Matrix P P ℂ)
    (b : O→S) (w : S→O→ℂ) (z : Fin k→ℂ) (a : O→ℂ)
    (ξ : S × (Fin k × Fin k)→ℂ) :
    (ginibreDualityFlavorCovarianceMatrix (Matrix.fromBlocks D 0 0 (Matrix.diagonal a)) z
      (fun i ↦ Matrix.fromBlocks (E i) 0 0 (Matrix.diagonal (fun o ↦ if b o=i then 1 else 0)))
      (fun i ↦ Matrix.fromBlocks (B i) 0 0 (Matrix.diagonal (w i))) ξ).submatrix
        (spatialOrdinaryCoordinateSplit P O k).symm (spatialOrdinaryCoordinateSplit P O k).symm=
      Matrix.fromBlocks (ginibreDualityFlavorCovarianceMatrix D z E B ξ) 0 0
        (Matrix.blockDiagonal (fun o ↦ ginibreOrdinaryCoordinateMatrix (fun t ↦ z t-a o)
          (fun i ↦ w i o) (b o) ξ)) := by
  ext p q
  rcases p with (⟨p,j⟩|⟨p,j⟩)|⟨(j|j),o⟩ <;>
    rcases q with (⟨q,j'⟩|⟨q,j'⟩)|⟨(j'|j'),o'⟩
  all_goals
    simp only [Matrix.submatrix_apply,spatialOrdinaryCoordinateSplit,Equiv.coe_fn_symm_mk,
      ginibreDualityFlavorCovarianceMatrix,ginibreOrdinaryCoordinateMatrix,Matrix.blockDiagonal_apply,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂,Matrix.of_apply,Matrix.conjTranspose_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.zero_apply,
      Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,ite_false,
      mul_zero,zero_mul,sub_zero,Finset.sum_const_zero,neg_zero,star_zero]
  all_goals
    try simp only [if_same,mul_zero,zero_mul,Finset.sum_const_zero,neg_zero,star_zero]
  all_goals
    try rfl
  all_goals
    try
      by_cases h : o=o'
      · subst o'
        simp [Matrix.diagonal_apply,ite_mul,Finset.sum_ite_eq]
      · simp [Matrix.diagonal_apply,h,Ne.symm h]
  all_goals split_ifs <;> rfl

theorem det_ginibreDualityFlavorCovarianceMatrix_spatialOrdinarySpecial
    [Fintype P] [Fintype O]
    (D : Matrix P P ℂ) (E B : S→Matrix P P ℂ)
    (b : O→S) (w : S→O→ℂ) (z : Fin k→ℂ) (a : O→ℂ)
    (ξ : S × (Fin k × Fin k)→ℂ) :
    (ginibreDualityFlavorCovarianceMatrix (Matrix.fromBlocks D 0 0 (Matrix.diagonal a)) z
      (fun i ↦ Matrix.fromBlocks (E i) 0 0 (Matrix.diagonal (fun o ↦ if b o=i then 1 else 0)))
      (fun i ↦ Matrix.fromBlocks (B i) 0 0 (Matrix.diagonal (w i))) ξ).det=
      (ginibreDualityFlavorCovarianceMatrix D z E B ξ).det *
        ∏ o : O,(ginibreOrdinaryCoordinateMatrix (fun t ↦ z t-a o) (fun i ↦ w i o) (b o) ξ).det := by
  have h := congrArg Matrix.det (spatialOrdinaryCoordinateSplit_submatrix D E B b w z a ξ)
  rwa [Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_blockDiagonal] at h

omit [DecidableEq S] in
theorem prod_ginibreOrdinaryCoordinateMatrix_spatialBlockPower {n : ℕ}
    (z : Fin k→ℂ) (a : S→ℂ) (w : S→S→ℂ) (ξ : S × (Fin k × Fin k)→ℂ) :
    (∏ o : S × Fin n,(ginibreOrdinaryCoordinateMatrix (fun t ↦ z t-a o.1)
      (fun j ↦ w j o.1) o.1 ξ).det)=
      ∏ i : S,(ginibreOrdinaryCoordinateMatrix (fun t ↦ z t-a i) (fun j ↦ w j i) i ξ).det^n := by
  simp only [Fintype.prod_prod_type,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end NHBandPoisson
