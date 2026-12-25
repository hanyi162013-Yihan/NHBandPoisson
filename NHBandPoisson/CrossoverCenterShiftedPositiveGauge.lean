module

public import NHBandPoisson.CrossoverCenterPositiveSkewGauge
public import NHBandPoisson.CrossoverCenterPositiveLocalGaugeJet

/-! Linear and quadratic edge gauges act on each cyclic offset by
the two endpoint matrices of that offset. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J" => Fin (l+1)
local notation "G" => Matrix ((J⊕J)×(F×F)) ((J⊕J)×(F×F)) ℂ

def crossoverCenterSpatialShift (d : J) : (J→M) →ₗ[ℂ] G where
  toFun U := ginibreShiftedBlockPerturbation false false d (fun i ↦ U i ⊗ₖ (1:M))
  map_add' U V := by
    simp only [Pi.add_apply,Matrix.add_kronecker,crossoverCenterShiftedTensor_add]
  map_smul' c U := by
    simp only [Pi.smul_apply,Matrix.smul_kronecker,ginibreShiftedBlockPerturbation,
      Matrix.kronecker_smul,Finset.smul_sum,RingHom.id_apply]

theorem crossoverCenterSpatialShift_apply (d : J) (U : J→M) :
    crossoverCenterSpatialShift d U=ginibreShiftedBlockPerturbation false false d (fun i ↦ U i ⊗ₖ (1:M)) := rfl

theorem crossoverCenterSpatialShift_zeroOffset (U : J→M) :
    crossoverCenterSpatialShift 0 U=crossoverCenterSpatialEdgeDiagonal U := rfl

theorem crossoverCenterSpatialShift_mul (d e : J) (U V : J→M) :
    crossoverCenterSpatialShift d U*crossoverCenterSpatialShift e V=
      crossoverCenterSpatialShift (d+e) (fun i ↦ U i*V (i+d)) := by
  simp only [crossoverCenterSpatialShift_apply,ginibreShiftedBlockPerturbation_mul,ite_true,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]

set_option maxHeartbeats 5800000 in
theorem crossoverEdgeLinearGauge_spatialShift (d : J) (c : ℂ) (U : J→M) :
    crossoverEdgeLinearGauge (crossoverCenterSpatialShift d (fun _ ↦ c • (1:M)))
      (crossoverCenterSpatialEdgeDiagonal U) =
      crossoverCenterSpatialShift d (fun i ↦ c • (U (i+d)-U i)) := by
  rw [← crossoverCenterSpatialShift_zeroOffset]
  simp only [crossoverEdgeLinearGauge,crossoverCenterSpatialShift_mul,add_zero,zero_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  rw [← map_sub]
  congr 1
  ext i a b
  simp only [Pi.sub_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,mul_sub]

set_option maxHeartbeats 8700000 in
theorem crossoverEdgeQuadraticGauge_spatialShift (d : J) (c : ℂ) (L U : J→M) :
    crossoverEdgeQuadraticGauge (crossoverCenterSpatialShift d (fun _ ↦ c • (1:M)))
      (crossoverCenterSpatialShift d L) (crossoverCenterSpatialEdgeDiagonal U) =
      crossoverCenterSpatialShift d (fun i ↦ crossoverCenterBlockGaugeQuadratic c (L i) (U i) (U (i+d))) := by
  rw [← crossoverCenterSpatialShift_zeroOffset]
  simp only [crossoverEdgeQuadraticGauge,pow_two,crossoverCenterSpatialShift_mul,zero_add,add_zero,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,← map_smul,← map_sub,← map_add]
  congr 1
  funext i
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,crossoverCenterBlockGaugeQuadratic,pow_two,
    smul_add,smul_smul,sub_eq_add_neg,smul_neg]
  module

private theorem crossoverEdgeQuadraticGauge_add (A B C D U : G) :
    crossoverEdgeQuadraticGauge (A+B) (C+D) U =
      crossoverEdgeQuadraticGauge A C U+crossoverEdgeQuadraticGauge B D U := by
  simp only [crossoverEdgeQuadraticGauge,Matrix.add_mul,Matrix.mul_add,smul_add]
  abel

private theorem crossoverEdgeQuadraticGauge_centerSite (U : J→M) :
    crossoverEdgeQuadraticGauge (ginibreShiftedBlockPerturbation true true 0 (fun _ ↦ (1:P))) 0
      (crossoverCenterSpatialEdgeDiagonal U)=0 := by
  simp only [crossoverEdgeQuadraticGauge,crossoverCenterSpatialEdgeDiagonal,pow_two,Matrix.zero_mul,
    Matrix.mul_zero,ginibreShiftedBlockPerturbation_mul,Bool.true_eq_false,Bool.false_eq_true,
    ite_false,ite_true,smul_zero,sub_zero,add_zero]

set_option maxHeartbeats 8500000 in
theorem crossoverEdgeQuadraticGauge_centerSpatial (hl : 3≤l+1) (L₀ L₁ L₂ U : J→M) :
    crossoverEdgeQuadraticGauge (ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P))
      (crossoverCenterSpatialShift 0 L₀+crossoverCenterSpatialShift 1 L₁+
        crossoverCenterSpatialShift (-1) L₂) (crossoverCenterSpatialEdgeDiagonal U)=
      crossoverCenterSpatialShift 0 (fun i ↦ crossoverCenterBlockGaugeQuadratic (4/9) (L₀ i) (U i) (U i))+
      crossoverCenterSpatialShift 1 (fun i ↦ crossoverCenterBlockGaugeQuadratic (1/9) (L₁ i) (U i) (U (i+1)))+
      crossoverCenterSpatialShift (-1) (fun i ↦ crossoverCenterBlockGaugeQuadratic (1/9) (L₂ i) (U i) (U (i+ -1))) := by
  rw [crossoverCenterFlat_shifted hl]
  have hs (d : J) (c : ℂ) : ginibreShiftedBlockPerturbation false false d (fun _ ↦ c • (1:P))=
      crossoverCenterSpatialShift d (fun _ ↦ c • (1:M)) := by
    simp only [crossoverCenterSpatialShift_apply,Matrix.smul_kronecker,Matrix.one_kronecker_one]
  rw [hs,hs,hs,← zero_add (crossoverCenterSpatialShift 0 L₀)]
  rw [crossoverEdgeQuadraticGauge_add,crossoverEdgeQuadraticGauge_add,crossoverEdgeQuadraticGauge_add,
    crossoverEdgeQuadraticGauge_centerSite,zero_add]
  simp only [crossoverEdgeQuadraticGauge_spatialShift,add_zero]

end NHBandPoisson
