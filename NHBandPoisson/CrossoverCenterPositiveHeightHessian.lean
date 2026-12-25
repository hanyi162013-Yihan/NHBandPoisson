module

public import NHBandPoisson.CrossoverCenterPhysicalMixedTrace

/-! The positive center trace-log Hessian depends only on the first
site variations of a periodic frame path. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "E" => Matrix (F⊕F) (F⊕F) ℂ
local notation "J" => Fin (l+1)
local notation "G" => Matrix ((J⊕J)×(F×F)) ((J⊕J)×(F×F)) ℂ
local notation "prev" => Equiv.symm (finRotate (l+1))
local notation "next" => finRotate (l+1)

set_option maxHeartbeats 9500000 in
theorem crossoverCenterPositiveCovarianceQuadratic_add_second (u U v V U' V' : M) :
    crossoverCenterPositiveCovarianceQuadratic u (U+U') v (V+V') =
      crossoverCenterPositiveCovarianceQuadratic u U v V+crossoverCenterPositiveCovarianceLinear U' V' := by
  unfold crossoverCenterPositiveCovarianceQuadratic crossoverCenterPositiveCovarianceLinear
  rw [Matrix.fromBlocks_add]
  simp only [Matrix.conjTranspose_add,smul_add,neg_add_rev,sub_eq_add_neg,add_assoc]
  abel

/-- The first variation of a relative frame from one site to another. -/
def crossoverCenterRelativeHeightLinear (S : J→M) (i j : J) : M := S j-S i

/-- The second variation of the same relative frame. -/
def crossoverCenterRelativeHeightQuadratic (S T : J→M) (i j : J) : M :=
  T j-T i+(S i)^2-S i*S j

def crossoverCenterPositiveHeightCovarianceQuadratic (S T : J→M) (i : J) : E :=
  crossoverCenterPositiveCovarianceQuadratic (crossoverCenterRelativeHeightLinear S i (prev i))
    (crossoverCenterRelativeHeightQuadratic S T i (prev i)) (crossoverCenterRelativeHeightLinear S i (next i))
    (crossoverCenterRelativeHeightQuadratic S T i (next i))

def crossoverCenterSpatialCovariancePerturbation (Q : J→E) : G :=
  crossoverCenterSpatialEdgePerturbation (fun i ↦ (Q i).toBlocks₁₁) (fun i ↦ (Q i).toBlocks₁₂)
    (fun i ↦ (Q i).toBlocks₂₁) (fun i ↦ (Q i).toBlocks₂₂)

set_option maxHeartbeats 10500000 in
theorem crossoverCenterSpatialCovariancePerturbation_add (Q R : J→E) :
    crossoverCenterSpatialCovariancePerturbation (Q+R)=
      crossoverCenterSpatialCovariancePerturbation Q+crossoverCenterSpatialCovariancePerturbation R := by
  have hBlock₁ (i : J) : ((Q+R) i).toBlocks₁₁=(Q i).toBlocks₁₁+(R i).toBlocks₁₁ := rfl
  have hBlock₂ (i : J) : ((Q+R) i).toBlocks₁₂=(Q i).toBlocks₁₂+(R i).toBlocks₁₂ := rfl
  have hBlock₃ (i : J) : ((Q+R) i).toBlocks₂₁=(Q i).toBlocks₂₁+(R i).toBlocks₂₁ := rfl
  have hBlock₄ (i : J) : ((Q+R) i).toBlocks₂₂=(Q i).toBlocks₂₂+(R i).toBlocks₂₂ := rfl
  simp only [crossoverCenterSpatialCovariancePerturbation,crossoverCenterSpatialEdgePerturbation,hBlock₁,hBlock₂,hBlock₃,hBlock₄]
  have h (i : J) : ((Q (next i)).toBlocks₁₁+(R (next i)).toBlocks₁₁)+((Q i).toBlocks₂₂+(R i).toBlocks₂₂)=
      ((Q (next i)).toBlocks₁₁+(Q i).toBlocks₂₂)+((R (next i)).toBlocks₁₁+(R i).toBlocks₂₂) := by abel
  simp_rw [h,Matrix.add_kronecker,crossoverCenterShiftedTensor_add]
  abel

set_option maxHeartbeats 10500000 in
theorem trace_centerPositiveHeightCovarianceQuadratic_independent (S T : J→M) :
    let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)
    (A⁻¹*crossoverCenterSpatialCovariancePerturbation (crossoverCenterPositiveHeightCovarianceQuadratic S T)).trace=
      (A⁻¹*crossoverCenterSpatialCovariancePerturbation (crossoverCenterPositiveHeightCovarianceQuadratic S 0)).trace := by
  intro A
  let Δ (i : J) := T (next i)-T i
  let L (i : J) := crossoverCenterPositiveCovarianceLinear (-Δ (prev i)) (Δ i)
  have hT : crossoverCenterPositiveHeightCovarianceQuadratic S T=
      crossoverCenterPositiveHeightCovarianceQuadratic S 0+L := by
    funext i
    have hRel (j : J) : crossoverCenterRelativeHeightQuadratic S T i j=
        crossoverCenterRelativeHeightQuadratic S 0 i j+(T j-T i) := by
      simp only [crossoverCenterRelativeHeightQuadratic,Pi.zero_apply,sub_zero,zero_add]
      abel
    change crossoverCenterPositiveCovarianceQuadratic _ _ _ _ = _
    unfold crossoverCenterPositiveHeightCovarianceQuadratic
    change crossoverCenterPositiveCovarianceQuadratic (crossoverCenterRelativeHeightLinear S i (prev i))
      (crossoverCenterRelativeHeightQuadratic S T i (prev i)) (crossoverCenterRelativeHeightLinear S i (next i))
      (crossoverCenterRelativeHeightQuadratic S T i (next i)) =
        crossoverCenterPositiveCovarianceQuadratic (crossoverCenterRelativeHeightLinear S i (prev i))
          (crossoverCenterRelativeHeightQuadratic S 0 i (prev i)) (crossoverCenterRelativeHeightLinear S i (next i))
          (crossoverCenterRelativeHeightQuadratic S 0 i (next i))+L i
    rw [hRel (prev i),hRel (next i),crossoverCenterPositiveCovarianceQuadratic_add_second]
    simp only [L,Δ,Equiv.apply_symm_apply,neg_sub]
  have hSum : (∑ i,(Δ i).trace)=0 := by
    simp only [Δ,Matrix.trace_sub,Finset.sum_sub_distrib,Equiv.sum_comp next (fun i ↦ (T i).trace),sub_self]
  have hL : crossoverCenterSpatialCovariancePerturbation L=crossoverCenterPositiveMatrixLinear Δ := by
    simp only [L,crossoverCenterSpatialCovariancePerturbation,crossoverCenterPositiveCovarianceLinear,
      Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,
      crossoverCenterPositiveMatrixLinear,neg_smul]
  rw [hT,crossoverCenterSpatialCovariancePerturbation_add,Matrix.mul_add,Matrix.trace_add,hL,
    trace_ginibreCenterInverse_mul_positiveMatrixLinear_of_sum_trace_zero Δ hSum,add_zero]

end NHBandPoisson
