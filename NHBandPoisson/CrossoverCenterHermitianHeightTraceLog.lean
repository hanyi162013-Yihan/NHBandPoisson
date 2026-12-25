module

public import NHBandPoisson.CrossoverCenterHermitianPositiveTraceLog

/-! A periodic Hermitian site height has the same contracted
second jet as the exponential jet of its mass differences. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J" => Fin (l+1)
local notation "G" => Matrix ((J⊕J)×(F×F)) ((J⊕J)×(F×F)) ℂ
local notation "prev" => Equiv.symm (finRotate (l+1))
local notation "next" => finRotate (l+1)
local notation "K" => ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)

def crossoverCenterPositiveHeightIncrement (S : J→M) (i : J) : M := S (next i)-S i

def crossoverCenterPositiveHeightTraceLog (S T : J→M) : ℂ :=
  crossoverEdgeTraceLogCoefficient K (crossoverCenterPositiveMatrixLinear (crossoverCenterPositiveHeightIncrement S))
    (crossoverCenterSpatialCovariancePerturbation (crossoverCenterPositiveHeightCovarianceQuadratic S T))

theorem crossoverCenterPositiveHeightTraceLog_independent (S T U : J→M) :
    crossoverCenterPositiveHeightTraceLog S T=crossoverCenterPositiveHeightTraceLog S U := by
  unfold crossoverCenterPositiveHeightTraceLog crossoverEdgeTraceLogCoefficient
  rw [trace_centerPositiveHeightCovarianceQuadratic_independent S T,
    trace_centerPositiveHeightCovarianceQuadratic_independent S U]

private theorem trace_centerPositiveCovarianceLinear_zero (u v : M)
    (hu : u.trace=0) (hv : v.trace=0) :
    let L := crossoverCenterPositiveCovarianceLinear u v
    L.toBlocks₁₁.trace=0 ∧ L.toBlocks₁₂.trace=0 ∧ L.toBlocks₂₁.trace=0 ∧ L.toBlocks₂₂.trace=0 := by
  simp only [crossoverCenterPositiveCovarianceLinear,Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,Matrix.trace_smul,Matrix.trace_sub,
    Matrix.trace_neg,Matrix.trace_add,Matrix.trace_conjTranspose,hu,hv,star_zero,add_zero,smul_zero,
    neg_zero,sub_zero,and_self]

private theorem crossoverCenterRelativeHeightQuadratic_sq (S : J→M) (i j : J) :
    crossoverCenterRelativeHeightQuadratic S (fun a ↦ (1/2:ℂ) • (S a)^2) i j =
      (1/2:ℂ) • (S j-S i)^2+(1/2:ℂ) • (S j*S i-S i*S j) := by
  simp only [crossoverCenterRelativeHeightQuadratic,pow_two,sub_eq_add_neg,Matrix.add_mul,Matrix.mul_add,
    Matrix.neg_mul,Matrix.mul_neg,smul_add,smul_neg]
  module

set_option maxHeartbeats 13000000 in
theorem crossoverCenterPositiveHeightTraceLog_mass (S T : J→M) :
    let H i := (2:ℂ) • crossoverCenterPositiveHeightIncrement S i
    let Q i := crossoverCenterHermitianPositiveLocalQuadratic (H (prev i)) (H i)
    crossoverCenterPositiveHeightTraceLog S T =
      crossoverEdgeTraceLogCoefficient K (crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • H i))
        (crossoverCenterSpatialCovariancePerturbation Q) := by
  intro H Q
  let T₀ (i : J) := (1/2:ℂ) • (S i)^2
  let E (i j : J) := (1/2:ℂ) • (S j*S i-S i*S j)
  let D (i : J) := crossoverCenterPositiveCovarianceLinear (E i (prev i)) (E i (next i))
  have hE (i j : J) : (E i j).trace=0 := by
    simp only [E,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_mul_comm (S j) (S i),sub_self,smul_zero]
  have hD (i : J) : (D i).toBlocks₁₁.trace=0 ∧ (D i).toBlocks₁₂.trace=0 ∧
      (D i).toBlocks₂₁.trace=0 ∧ (D i).toBlocks₂₂.trace=0 :=
    trace_centerPositiveCovarianceLinear_zero _ _ (hE _ _) (hE _ _)
  have h₂ (U : M) : (1/2:ℂ) • ((2:ℂ) • U)=U := by rw [smul_smul]; norm_num
  have h₂neg (U : M) : (-(1/2):ℂ) • ((2:ℂ) • U)= -U := by rw [neg_smul,h₂]
  have h₈ (U : M) : (1/8:ℂ) • (((2:ℂ) • U)^2)=(1/2:ℂ) • U^2 := by
    rw [pow_two,pow_two,Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_smul]
    norm_num
  have hQ : crossoverCenterPositiveHeightCovarianceQuadratic S T₀=Q+D := by
    funext i
    unfold crossoverCenterPositiveHeightCovarianceQuadratic
    change crossoverCenterPositiveCovarianceQuadratic (crossoverCenterRelativeHeightLinear S i (prev i))
      (crossoverCenterRelativeHeightQuadratic S T₀ i (prev i)) (crossoverCenterRelativeHeightLinear S i (next i))
      (crossoverCenterRelativeHeightQuadratic S T₀ i (next i))=Q i+D i
    rw [crossoverCenterRelativeHeightQuadratic_sq,crossoverCenterRelativeHeightQuadratic_sq,
      crossoverCenterPositiveCovarianceQuadratic_add_second]
    simp only [Q,D,E,H,crossoverCenterHermitianPositiveLocalQuadratic,crossoverCenterRelativeHeightLinear,
      crossoverCenterPositiveHeightIncrement,Equiv.apply_symm_apply,h₈,h₂,h₂neg,neg_sub]
    rw [show (S (prev i)-S i)^2=(S i-S (prev i))^2 from by rw [← neg_sub (S i),neg_sq]]
  have hD₀ : (K⁻¹*crossoverCenterSpatialCovariancePerturbation D).trace=0 := by
    unfold crossoverCenterSpatialCovariancePerturbation
    rw [trace_ginibreCenterInverse_mul_spatialEdge]
    simp only [(hD _).1,(hD _).2.1,(hD _).2.2.1,(hD _).2.2.2,Finset.sum_const_zero,
      add_zero,mul_zero]
  rw [crossoverCenterPositiveHeightTraceLog_independent S T T₀]
  simp only [crossoverCenterPositiveHeightTraceLog,H,h₂,hQ,crossoverCenterSpatialCovariancePerturbation_add,
    crossoverEdgeTraceLogCoefficient,Matrix.mul_add,Matrix.trace_add,hD₀,add_zero]

end NHBandPoisson
