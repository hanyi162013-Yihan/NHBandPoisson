module

public import NHBandPoisson.CrossoverCenterPositiveHeightGauge

/-! The second-order triangular frame trace agrees with the
Hermitian mass trace on a closed first-order tangent array. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J" => Fin (l+1)
local notation "B" => Matrix (F⊕F) (F⊕F) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "prev" => Equiv.symm (finRotate (l+1))
local notation "next" => finRotate (l+1)
local notation "K" => ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)

def crossoverCenterPositiveIncrementQuadratic (U V : J→M) (i : J) : B :=
  crossoverCenterPositiveCovarianceQuadratic (-U (prev i)) ((U (prev i))^2-V (prev i)) (U i) (V i)

set_option maxHeartbeats 8000000 in
theorem trace_ginibreFrameQuadraticPart (x : X) :
    (ginibreFrameQuadraticPart x).trace=(1/2:ℂ)*(ginibreFrameLinearPart x ^ 2).trace := by
  let N := ginibreFrameShear x
  let E := Matrix.diagonal (fun i ↦ Complex.ofReal (x.1 i/2))
  have hN : (N*N).trace=0 := by
    rw [Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.diag_apply,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j < i
    · rw [show N j i=0 from ginibreFrameShear_lower x h,mul_zero]
    · simp only [N,ginibreFrameShear,Matrix.of_apply,dite_eq_right h,zero_mul]
  have hNE : (N*E).trace=0 := by
    rw [Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    simp only [Matrix.diag_apply,E,Matrix.mul_diagonal,N,ginibreFrameShear_diag,zero_mul]
  have hEN : (E*N).trace=0 := (Matrix.trace_mul_comm E N).trans hNE
  change (N^2+N*E+(1/2:ℂ) • E^2).trace=(1/2:ℂ)*((N+E)^2).trace
  simp only [pow_two,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,Matrix.trace_smul,
    smul_eq_mul,hN,hNE,hEN,zero_add]

set_option maxHeartbeats 12500000 in
private theorem trace_centerPositiveIncrementQuadratic_eq_height
    (S V : J→M) (hV : (∑ i, (V i).trace)=
      ∑ i, (1/2:ℂ)*((crossoverCenterPositiveHeightIncrement S i)^2).trace) :
    let U := crossoverCenterPositiveHeightIncrement S
    (K⁻¹*crossoverCenterSpatialCovariancePerturbation (crossoverCenterPositiveIncrementQuadratic U V)).trace =
      (K⁻¹*crossoverCenterSpatialCovariancePerturbation (crossoverCenterPositiveHeightCovarianceQuadratic S 0)).trace := by
  intro U
  let V₀ i := crossoverCenterRelativeHeightQuadratic S 0 i (next i)
  let W i := V i-V₀ i
  let L i := crossoverCenterPositiveCovarianceLinear (-W (prev i)) (W i)
  have hV₀ (i : J) : (V₀ i).trace=
      (1/2:ℂ)*((U i)^2).trace+(1/2:ℂ)*(((S i)^2).trace-((S (next i))^2).trace) := by
    simp only [V₀,U,crossoverCenterRelativeHeightQuadratic,crossoverCenterPositiveHeightIncrement,Pi.zero_apply,
      sub_self,zero_add,pow_two,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,
      Matrix.trace_mul_comm (S (next i)) (S i)]
    ring
  have hW : (∑ i,(W i).trace)=0 := by
    simp only [W,Matrix.trace_sub,Finset.sum_sub_distrib,hV,hV₀,Finset.sum_add_distrib,← Finset.mul_sum,
      Equiv.sum_comp next (fun i ↦ ((S i)^2).trace),sub_self,mul_zero,add_zero,U]
  have hRel (i : J) : (U (prev i))^2-V₀ (prev i)=crossoverCenterRelativeHeightQuadratic S 0 i (prev i) := by
    simp only [U,V₀,crossoverCenterPositiveHeightIncrement,crossoverCenterRelativeHeightQuadratic,
      Equiv.apply_symm_apply,Pi.zero_apply,sub_self,zero_add,pow_two,sub_eq_add_neg,
      Matrix.add_mul,Matrix.mul_add,Matrix.neg_mul,Matrix.mul_neg,neg_add_rev,neg_neg]
    abel
  have hQ : crossoverCenterPositiveIncrementQuadratic U V =
      crossoverCenterPositiveHeightCovarianceQuadratic S 0+L := by
    funext i
    have h₀ : (U (prev i))^2-V (prev i) = ((U (prev i))^2-V₀ (prev i))-W (prev i) := by
      unfold W
      abel
    have h₁ : V i=V₀ i+W i := by unfold W; abel
    unfold crossoverCenterPositiveIncrementQuadratic
    rw [h₀,sub_eq_add_neg,hRel,h₁,crossoverCenterPositiveCovarianceQuadratic_add_second]
    simp only [L,V₀,U,crossoverCenterPositiveHeightCovarianceQuadratic,crossoverCenterPositiveHeightIncrement,
      crossoverCenterRelativeHeightLinear,Equiv.apply_symm_apply,neg_sub,Pi.add_apply]
  have hL : crossoverCenterSpatialCovariancePerturbation L=crossoverCenterPositiveMatrixLinear W := by
    simp only [L,crossoverCenterPositiveMatrixLinear,crossoverCenterSpatialCovariancePerturbation,
      crossoverCenterPositiveCovarianceLinear,Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,neg_smul]
  rw [hQ,crossoverCenterSpatialCovariancePerturbation_add,Matrix.mul_add,Matrix.trace_add,hL,
    trace_ginibreCenterInverse_mul_positiveMatrixLinear_of_sum_trace_zero W hW,add_zero]

set_option maxHeartbeats 15000000 in
theorem crossoverEdgeTraceLogCoefficient_center_triangular_tangent_reduction (hl : 3≤l+1)
    (x : J→X) (hx : (∑ i,ginibreFrameLinearPart (x i))=0) :
    let U := ginibreFrameLinearPart ∘ x
    let H i := hermitianMatrixOfCoordinates (x i)
    crossoverEdgeTraceLogCoefficient K (crossoverCenterPositiveMatrixLinear U)
      (crossoverCenterSpatialCovariancePerturbation
        (fun i ↦ crossoverCenterPhysicalPositiveLocalQuadratic (x (prev i)) (x i))) =
      crossoverEdgeTraceLogCoefficient K (crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • H i))
        (crossoverCenterSpatialCovariancePerturbation
          (fun i ↦ crossoverCenterHermitianPositiveLocalQuadratic (H (prev i)) (H i))) := by
  intro U H
  let V := ginibreFrameQuadraticPart ∘ x
  let S := crossoverCyclicPrimitive U
  have hS : crossoverCenterPositiveHeightIncrement S=U := by
    funext i
    exact crossoverCyclicPrimitive_difference U hx i
  have hV : (∑ i,(V i).trace)=
      ∑ i, (1/2:ℂ)*((crossoverCenterPositiveHeightIncrement S i)^2).trace := by
    simp only [V,hS,U,Function.comp_apply,trace_ginibreFrameQuadraticPart]
  have hQ : (fun i ↦ crossoverCenterPhysicalPositiveLocalQuadratic (x (prev i)) (x i))=
      crossoverCenterPositiveIncrementQuadratic U V := rfl
  have hTrace := trace_centerPositiveIncrementQuadratic_eq_height S V hV
  rw [hS] at hTrace
  have hFirst : crossoverEdgeTraceLogCoefficient K (crossoverCenterPositiveMatrixLinear U)
      (crossoverCenterSpatialCovariancePerturbation (crossoverCenterPositiveIncrementQuadratic U V)) =
      crossoverCenterPositiveHeightTraceLog S 0 := by
    unfold crossoverCenterPositiveHeightTraceLog crossoverEdgeTraceLogCoefficient
    rw [hS,hTrace]
  have hH (i : J) : (2:ℂ) • crossoverCenterPositiveHeightIncrement (crossoverCenterHermitianPart ∘ S) i=H i := by
    have hi := congrFun hS i
    change S (next i)-S i=ginibreFrameLinearPart (x i) at hi
    change _=hermitianMatrixOfCoordinates (x i)
    rw [← ginibreFrameLinearPart_add_conjTranspose,← hi,Matrix.conjTranspose_sub]
    simp only [crossoverCenterPositiveHeightIncrement,Function.comp_apply,crossoverCenterHermitianPart,
      smul_sub,smul_smul]
    norm_num
    abel
  rw [hQ,hFirst,crossoverCenterPositiveHeightTraceLog_hermitian hl,
    crossoverCenterPositiveHeightTraceLog_mass]
  simp only [hH]

end NHBandPoisson
