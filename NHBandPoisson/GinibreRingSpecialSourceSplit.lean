module

public import NHBandPoisson.GinibreSpecialFlavorCompression
public import NHBandPoisson.GinibreRingResidualBlock
public import NHBandPoisson.GinibreRingAugmentedGauge
public import NHBandPoisson.GinibreRingRadialReplacement

/-! The ring special determinant splits exactly into the scalar regression
and the microscopic residual, in the same flavor coordinates as the local
augmented operator. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J × F
local notation "N" => I × F
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix I F ℂ
local notation "P" => Fin (k*l)

private theorem ginibreAmbientFlagMean_scalar_add
    (E Λ : J → Matrix I I ℂ) (Q : V) (a : ℂ) (T : M) :
    ginibreAmbientFlagMean E Λ Q (a • (1:M)+T)=
      a • ginibreAmbientFlagMean E Λ Q (1:M)+ginibreAmbientFlagMean E Λ Q T := by
  simp only [ginibreAmbientFlagMean,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Finset.sum_add_distrib,Finset.smul_sum]

theorem ginibreRingSpecialSource_eq_scalar_add_residual
    (Q : V) (a : ℂ) (z : F → ℂ) (T D : M) (ε : ℝ)
    (hz : Matrix.diagonal z=a • (1:M)+(ε:ℂ) • D) :
    (1 : Matrix I I ℂ) ⊗ₖ Matrix.diagonal z -
      ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q (a • (1:M)+T) ⊗ₖ (1:M) =
    a • ((1 : Matrix N N ℂ) -
      ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q (1:M) ⊗ₖ (1:M))+
      ginibreRingResidualBlock Q T D ε := by
  rw [hz,ginibreAmbientFlagMean_scalar_add,ginibreRingResidualBlock,Matrix.kronecker_add,
    Matrix.add_kronecker,Matrix.kronecker_smul,Matrix.smul_kronecker,Matrix.one_kronecker_one,smul_sub]
  abel

theorem ginibreRingAmplitudeFlavorDiagonal (X : J → M) :
    (∑ i, ginibreRingAmplitudeBlock i ⊗ₖ X i).submatrix (Equiv.prodAssoc J F F).symm
        (Equiv.prodAssoc J F F).symm=ginibreRingFlavorDiagonal X := by
  ext ⟨i,a,p⟩ ⟨j,b,q⟩
  change (∑ s, ginibreRingAmplitudeBlock (k:=k) s ⊗ₖ X s) ((i,a),p) ((j,b),q) =
    (if (i,a)=(j,b) then X i else 0) p q
  by_cases h : (i,a)=(j,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp only [Matrix.sum_apply,ginibreRingAmplitudeBlock,Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply_eq,ite_true,ite_mul,one_mul,zero_mul]
    simp
  · simp only [Matrix.sum_apply,ginibreRingAmplitudeBlock,Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply_ne _ h,if_neg h,Matrix.zero_apply,zero_mul,Finset.sum_const_zero]

theorem det_ginibreRingSpecialRadialFactor_eq_scalar_add_residual
    (z : F → ℂ) (a : ℂ) (T D : M) (ε : ℝ) (Q : V) (U : Matrix I P ℂ)
    (X : J → M) (Y : J → ComplexUnitary F) (hU : Uᴴ*U=1)
    (hz : Matrix.diagonal z=a • (1:M)+(ε:ℂ) • D) :
    let e := (Equiv.prodAssoc J F F).symm
    let U₁ := (U ⊗ₖ (1:M)).submatrix e id
    let B := ginibreRingFlavorDiagonal (fun i ↦ X i*(Y i).val)
    let C := (∑ i, flagRowResidualCovariance (ginibreRingAmplitudeActive i) Q ⊗ₖ (Y i).valᴴ).submatrix e e
    let G := (1 : Matrix N N ℂ) -
      ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q (1:M) ⊗ₖ (1:M)
    let M₁ := (a • G+ginibreRingResidualBlock Q T D ε).submatrix e e
    ginibreRingSpecialRadialFactor z (a • (1:M)+T) Q U X Y =
      (Matrix.fromBlocks (U₁ᴴ*B*U₁) (U₁ᴴ*M₁*U₁) (-(U₁ᴴ*M₁ᴴ*U₁)) (U₁ᴴ*C*U₁)).det := by
  intro e U₁ B C G M₁
  rw [ginibreRingSpecialRadialFactor,det_ginibreFormalSpecialMatrix_eq_flavorCompression _ _ _ _ _ _ _ _ hU,
    ginibreRingSpecialSource_eq_scalar_add_residual Q a z T D ε hz]
  congr 1
  have hB : B=(∑ i, ginibreRingAmplitudeBlock (k:=k) i ⊗ₖ (X i*(Y i).val)).submatrix e e :=
    (ginibreRingAmplitudeFlavorDiagonal (fun i ↦ X i*(Y i).val)).symm
  simp only [hB,U₁,C,M₁,G,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

end NHBandPoisson
