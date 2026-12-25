module

public import NHBandPoisson.GinibreSupportedFlagFactors

/-! Relabeling the ambient and complementary coordinates of the projected flavor matrix. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {I J P Q₀ S : Type*} [Fintype I] [Fintype J] [Fintype P] [Fintype Q₀]
  [DecidableEq P] [DecidableEq Q₀] [Fintype S] {k : ℕ}

def ginibreFlavorIndexEquiv (e : Q₀ ≃ P) (k : ℕ) :
    GinibreFlavorIndex Q₀ k ≃ GinibreFlavorIndex P k :=
  let f := e.prodCongr (Equiv.refl (Fin k))
  f.sumCongr f

omit [Fintype P] [Fintype Q₀] in
theorem ginibreDualityFlavorCovarianceMatrix_reindex (e : Q₀ ≃ P)
    (D : Matrix P P ℂ) (z : Fin k → ℂ) (E B : S → Matrix P P ℂ)
    (ξ : S × (Fin k × Fin k) → ℂ) :
    ginibreDualityFlavorCovarianceMatrix (D.submatrix e e) z
      (fun i ↦ (E i).submatrix e e) (fun i ↦ (B i).submatrix e e) ξ =
      (ginibreDualityFlavorCovarianceMatrix D z E B ξ).submatrix
        (ginibreFlavorIndexEquiv e k) (ginibreFlavorIndexEquiv e k) := by
  ext (⟨i,a⟩|⟨i,a⟩) (⟨j,b⟩|⟨j,b⟩) <;>
    simp only [ginibreDualityFlavorCovarianceMatrix,Matrix.submatrix_apply,ginibreFlavorIndexEquiv,
      Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.refl_apply,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      Matrix.blockDiagonal_apply,Matrix.conjTranspose_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,e.injective.eq_iff,Matrix.of_apply]

private theorem submatrix_id_middle {A B C D E : Type*} [Fintype B]
    (M : Matrix A B ℂ) (N : Matrix B C ℂ) (a : D → A) (c : E → C) :
    M.submatrix a id * N.submatrix id c = (M*N).submatrix a c :=
  Matrix.submatrix_mul_equiv M N a (Equiv.refl B) c

private theorem submatrix_sum_fintype {A B C D : Type*}
    (M : S → Matrix A B ℂ) (a : C → A) (b : D → B) :
    (∑ i, M i).submatrix a b = ∑ i, (M i).submatrix a b := by
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.sum_apply]

omit [Fintype P] [Fintype Q₀] [DecidableEq P] [DecidableEq Q₀] [Fintype S] in
theorem flagConstraintCovariance_reindex (e : J ≃ I) (Λ : Matrix I I ℂ)
    (V : Matrix I (Fin k) ℂ) :
    flagConstraintCovariance (Λ.submatrix e e) (V.submatrix e id) =
      flagConstraintCovariance Λ V := by
  simp only [flagConstraintCovariance,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

omit [Fintype P] [Fintype Q₀] [DecidableEq P] [DecidableEq Q₀] [Fintype S] in
theorem flagRowResidualCovariance_reindex (e : J ≃ I) (Λ : Matrix I I ℂ)
    (V : Matrix I (Fin k) ℂ) :
    flagRowResidualCovariance (Λ.submatrix e e) (V.submatrix e id) =
      (flagRowResidualCovariance Λ V).submatrix e e := by
  rw [flagRowResidualCovariance,flagConstraintCovariance_reindex,flagRowResidualCovariance]
  let C := (flagConstraintCovariance Λ V)⁻¹
  change Λ.submatrix e e - Λ.submatrix e e * V.submatrix e id * C * (V.submatrix e id)ᴴ *
      Λ.submatrix e e = Λ.submatrix e e - (Λ*V*C*Vᴴ*Λ).submatrix e e
  have hC : (Λ*V).submatrix e id * C = ((Λ*V)*C).submatrix e id := by
    simpa only [Matrix.submatrix_id_id] using submatrix_id_middle (Λ*V) C e id
  simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hC,submatrix_id_middle]

omit [DecidableEq P] [DecidableEq Q₀] [Fintype S] in
theorem flagComplementCovariance_reindex (e : J ≃ I) (f : Q₀ ≃ P) (Λ : Matrix I I ℂ)
    (V : Matrix I (Fin k) ℂ) (U : Matrix I P ℂ) :
    flagComplementCovariance (Λ.submatrix e e) (V.submatrix e id) (U.submatrix e f) =
      (flagComplementCovariance Λ V U).submatrix f f := by
  simp only [flagComplementCovariance,flagRowResidualCovariance_reindex,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]

omit [Fintype P] [Fintype Q₀] [DecidableEq P] [DecidableEq Q₀] in
theorem ginibreProjectedFlagMean_reindex (e : J ≃ I) (f : Q₀ ≃ P)
    (E Λ : S → Matrix I I ℂ) (V : Matrix I (Fin k) ℂ) (U : Matrix I P ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) :
    ginibreProjectedFlagMean (fun i ↦ (E i).submatrix e e) (fun i ↦ (Λ i).submatrix e e)
      (V.submatrix e id) (U.submatrix e f) A =
    (ginibreProjectedFlagMean E Λ V U A).submatrix f f := by
  unfold ginibreProjectedFlagMean
  have hA : (V.submatrix e id) * A = (V*A).submatrix e id := by
    simpa only [Matrix.submatrix_id_id] using submatrix_id_middle V A e id
  have hB (i : S) : (flagConstraintCovariance (Λ i) V)⁻¹ * (Vᴴ.submatrix id e) =
      (((flagConstraintCovariance (Λ i) V)⁻¹)*Vᴴ).submatrix id e := by
    simpa only [Matrix.submatrix_id_id] using submatrix_id_middle (flagConstraintCovariance (Λ i) V)⁻¹ Vᴴ id e
  simp_rw [flagConstraintCovariance_reindex,Matrix.conjTranspose_submatrix,hA,hB,
    Matrix.submatrix_mul_equiv,submatrix_id_middle,← submatrix_sum_fintype]
  simp only [Matrix.submatrix_mul_equiv]

theorem ginibreProjectedFlagDualMatrix_reindex (e : J ≃ I) (f : Q₀ ≃ P)
    (E Λ : S → Matrix I I ℂ) (V : Matrix I (Fin k) ℂ) (U : Matrix I P ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (z : Fin k → ℂ) (ξ : S × (Fin k × Fin k) → ℂ) :
    ginibreProjectedFlagDualMatrix (fun i ↦ (E i).submatrix e e) (fun i ↦ (Λ i).submatrix e e)
      (V.submatrix e id) (U.submatrix e f) A z ξ =
    (ginibreProjectedFlagDualMatrix E Λ V U A z ξ).submatrix
      (ginibreFlavorIndexEquiv f k) (ginibreFlavorIndexEquiv f k) := by
  simp only [ginibreProjectedFlagDualMatrix,ginibreProjectedFlagMean_reindex,flagComplementCovariance_reindex,
    Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,ginibreDualityFlavorCovarianceMatrix_reindex]

end NHBandPoisson
