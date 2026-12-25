module

public import NHBandPoisson.CrossoverArcSpatialOrdinaryFactorization
public import NHBandPoisson.GinibreSupportedFlagFactors

/-! In adapted amplitude and ordinary coordinates, a spatial Schur
mean is supported on the amplitudes. The complementary test source
is the diagonal mean on the ordinary coordinates. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I O P S : Type*} [Fintype I] [Fintype O] [Fintype P] [Fintype S]
  [DecidableEq O] [DecidableEq P] [DecidableEq S] {k : ℕ}
local notation "K" => Fin k
local notation "diagBlocks" => fun A B ↦ Matrix.fromBlocks A 0 0 B

def ginibreSpatialProjectedFlagMean (E Λ : S→Matrix I I ℂ)
    (Q : Matrix I K ℂ) (L H : Matrix I P ℂ) (a : S→Matrix K K ℂ) (Z : Matrix I I ℂ) :
    Matrix P P ℂ :=
  Lᴴ*((∑ i : S,E i*(Q*a i)*((flagConstraintCovariance (Λ i) Q)⁻¹*Qᴴ*Λ i))-Z)*H

theorem schurFlagCoordinateComplement_compress_mixed
    (L H : Matrix I P ℂ) (M : Matrix I I ℂ) (N : Matrix O O ℂ) :
    (schurFlagCoordinateComplement L)ᴴ*diagBlocks M N*schurFlagCoordinateComplement H=
      diagBlocks (Lᴴ*M*H) N := by
  simp only [schurFlagCoordinateComplement,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]

private theorem spatialFlagRegressionTerm_blockOrdinary
    (E Λ : Matrix I I ℂ) (Eₒ Λₒ : Matrix O O ℂ) (Q : Matrix I K ℂ) (a : Matrix K K ℂ) :
    let Q' := Matrix.fromRows Q (0 : Matrix O K ℂ)
    let Λ' := diagBlocks Λ Λₒ
    diagBlocks E Eₒ*(Q'*a)*((flagConstraintCovariance Λ' Q')⁻¹*Q'ᴴ*Λ')=
      diagBlocks (E*(Q*a)*((flagConstraintCovariance Λ Q)⁻¹*Qᴴ*Λ)) (0:Matrix O O ℂ) := by
  dsimp only
  simp only [flagConstraintCovariance_blockOrdinary,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_zero,Matrix.fromRows_mul,Matrix.fromBlocks_mul_fromRows,
    Matrix.mul_fromCols,Matrix.fromCols_mul_fromBlocks,Matrix.mul_zero,Matrix.zero_mul,add_zero]
  ext (i|i) (j|j) <;> simp

theorem ginibreSpatialProjectedFlagMean_blockOrdinary
    (E Λ : S→Matrix I I ℂ) (Eₒ Λₒ : S→Matrix O O ℂ)
    (Q : Matrix I K ℂ) (L H : Matrix I P ℂ) (a : S→Matrix K K ℂ)
    (Z : Matrix I I ℂ) (Zₒ : Matrix O O ℂ) :
    ginibreSpatialProjectedFlagMean (fun i ↦ diagBlocks (E i) (Eₒ i))
      (fun i ↦ diagBlocks (Λ i) (Λₒ i)) (Matrix.fromRows Q 0)
      (schurFlagCoordinateComplement L) (schurFlagCoordinateComplement H) a (diagBlocks Z Zₒ)=
      diagBlocks (ginibreSpatialProjectedFlagMean E Λ Q L H a Z) (-Zₒ) := by
  unfold ginibreSpatialProjectedFlagMean
  simp only [spatialFlagRegressionTerm_blockOrdinary]
  have h (D : S→Matrix I I ℂ) :
      ((∑ i,diagBlocks (D i) (0:Matrix O O ℂ))-diagBlocks Z Zₒ)=diagBlocks ((∑ i,D i)-Z) (-Zₒ) := by
    ext (i|i) (j|j) <;>
      simp only [Matrix.sum_apply,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.sub_apply,Matrix.zero_apply,
        Finset.sum_const_zero,sub_zero,sub_self,zero_sub,Matrix.neg_apply]
  rw [h,schurFlagCoordinateComplement_compress_mixed]

theorem det_ginibreSpatialProjectedFlagDual_blockOrdinary
    (E Λ : S→Matrix I I ℂ) (b : O→S) (w : S→O→ℂ)
    (Q : Matrix I K ℂ) (L H : Matrix I P ℂ) (a : S→Matrix K K ℂ)
    (Z : Matrix I I ℂ) (Zₒ : O→ℂ) (z : K→ℂ) (ξ : S × (K × K)→ℂ) :
    let E' (i : S) := diagBlocks (E i) (Matrix.diagonal (fun o : O ↦ if b o=i then 1 else 0))
    let Λ' (i : S) := diagBlocks (Λ i) (Matrix.diagonal (w i))
    let Q' := Matrix.fromRows Q (0:Matrix O K ℂ)
    let L' : Matrix (I⊕O) (P⊕O) ℂ := schurFlagCoordinateComplement L
    let H' : Matrix (I⊕O) (P⊕O) ℂ := schurFlagCoordinateComplement H
    let Z' := diagBlocks Z (Matrix.diagonal Zₒ)
    (ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean E' Λ' Q' L' H' a Z') z
      (fun i ↦ L'ᴴ*E' i*L') (fun i ↦ flagComplementCovariance (Λ' i) Q' H') ξ).det=
      (ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean E Λ Q L H a Z) z
        (fun i ↦ Lᴴ*E i*L) (fun i ↦ flagComplementCovariance (Λ i) Q H) ξ).det*
        ∏ o : O,(ginibreOrdinaryCoordinateMatrix (fun t ↦ z t+Zₒ o) (fun i ↦ w i o) (b o) ξ).det := by
  intro E' Λ' Q' L' H' Z'
  simp only [E',Λ',Q',L',H',Z',ginibreSpatialProjectedFlagMean_blockOrdinary,
    schurFlagCoordinateComplement_compress,flagComplementCovariance_blockOrdinary]
  have hN : -Matrix.diagonal Zₒ=Matrix.diagonal (fun o ↦ -Zₒ o) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.diagonal_apply,h]
  rw [hN,det_ginibreDualityFlavorCovarianceMatrix_spatialOrdinarySpecial]
  simp [sub_neg_eq_add]

end NHBandPoisson
