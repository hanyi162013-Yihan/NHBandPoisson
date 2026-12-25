module

public import NHBandPoisson.CrossoverCenterPhysicalTraceLogSplit

/-! The mixed term of the actual center trace-log is a finite
combination of the scalar spatial and compact trace correlations. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "prev" => Equiv.symm (finRotate (l+1))
local notation "next" => finRotate (l+1)

def crossoverCenterPhysicalMixedTraceLog (x : J→X) (Y : J→M) : ℂ :=
  let K := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)
  let B := crossoverCenterPositiveMatrixLinear (ginibreFrameLinearPart ∘ x)
  let A := crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i)
  (K⁻¹*crossoverCenterMixedPhysicalSecond x Y).trace-((K⁻¹*B)*(K⁻¹*A)).trace

set_option maxHeartbeats 11500000 in
theorem crossoverCenterPhysicalMixedTraceLog_eq_scalar_lags (x : J→X) (Y : J→M) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let L (i : J) := crossoverCenterPhysicalPositiveLocalLinear (x (prev i)) (x i)
    let z (i : J) := ((-Complex.I) • Y i).trace
    let b₀ (i : J) := ((L (next i)).toBlocks₁₁+(L i).toBlocks₂₂).trace
    let b₁ (i : J) := (L (next i)).toBlocks₁₂.trace
    let b₂ (i : J) := (L i).toBlocks₂₁.trace
    crossoverCenterPhysicalMixedTraceLog x Y =
      G⁻¹ (.inr 0) (.inr 0)*(∑ i, (L (next i)).toBlocks₁₁.trace*z i)+
      G⁻¹ (.inr 1) (.inr 0)*(∑ i, b₁ i*z i)-
      ((∑ j : J, crossoverCenterMixedEdgeLag 0 j*∑ i, b₀ i*z (i+j))+
       (∑ j : J, crossoverCenterMixedEdgeLag 1 j*∑ i, b₁ i*z (i+j))+
       (∑ j : J, crossoverCenterMixedEdgeLag (-1) j*∑ i, b₂ i*z (i+j))) := by
  intro G L z b₀ b₁ b₂
  let K := G ⊗ₖ (1:P)
  let Z (i : J) := (-Complex.I) • Y i
  let A := crossoverCenterAngularEdgePerturbation Z
  let B₀ (i : J) := (L (next i)).toBlocks₁₁+(L i).toBlocks₂₂
  let B₁ (i : J) := (L (next i)).toBlocks₁₂
  let B₂ (i : J) := (L i).toBlocks₂₁
  have hPure : crossoverCenterPositiveMatrixLinear (ginibreFrameLinearPart ∘ x)=
      ginibreShiftedBlockPerturbation false false 0 (fun i ↦ B₀ i ⊗ₖ (1:M))+
      ginibreShiftedBlockPerturbation false false 1 (fun i ↦ B₁ i ⊗ₖ (1:M))+
      ginibreShiftedBlockPerturbation false false (-1) (fun i ↦ B₂ i ⊗ₖ (1:M)) := by
    simp only [crossoverCenterPositiveMatrixLinear,crossoverCenterSpatialEdgePerturbation,Function.comp_apply,
      B₀,B₁,B₂,L,crossoverCenterPhysicalPositiveLocalLinear,crossoverCenterPositiveCovarianceLinear,
      Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,
      Matrix.toBlocks_fromBlocks₂₂,neg_smul]
  unfold crossoverCenterPhysicalMixedTraceLog
  rw [hPure]
  change (K⁻¹*(ginibreShiftedBlockPerturbation false false 0 (fun i ↦ (L (next i)).toBlocks₁₁ ⊗ₖ Z i)+
    ginibreShiftedBlockPerturbation false false 1 (fun i ↦ B₁ i ⊗ₖ Z i))).trace-
    ((K⁻¹*(ginibreShiftedBlockPerturbation false false 0 (fun i ↦ B₀ i ⊗ₖ (1:M))+
      ginibreShiftedBlockPerturbation false false 1 (fun i ↦ B₁ i ⊗ₖ (1:M))+
      ginibreShiftedBlockPerturbation false false (-1) (fun i ↦ B₂ i ⊗ₖ (1:M))))*(K⁻¹*A)).trace=_
  rw [Matrix.mul_add,Matrix.trace_add,trace_ginibreCenterInverse_mul_mixedEdge 0,
    trace_ginibreCenterInverse_mul_mixedEdge 1]
  rw [Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,Matrix.trace_add,Matrix.trace_add,
    trace_ginibreCenterInverse_mul_spatialAngularEdge_pair 0 B₀ Z,
    trace_ginibreCenterInverse_mul_spatialAngularEdge_pair 1 B₁ Z,
    trace_ginibreCenterInverse_mul_spatialAngularEdge_pair (-1) B₂ Z]

set_option maxHeartbeats 6500000 in
theorem trace_crossoverCenterPhysicalPositiveLocalLinear (x y : X) :
    let p := ∑ i : F,(x.1 i/2:ℝ)
    let q := ∑ i : F,(y.1 i/2:ℝ)
    let L := crossoverCenterPhysicalPositiveLocalLinear x y
    L.toBlocks₁₁.trace = ((4*p+2*q)/27:ℝ) ∧ L.toBlocks₁₂.trace = ((-p+4*q)/27:ℝ) ∧
    L.toBlocks₂₁.trace = ((-p+4*q)/27:ℝ) ∧ L.toBlocks₂₂.trace = ((-2*p+8*q)/27:ℝ) := by
  intro p q L
  have h (u : X) : (ginibreFrameLinearPart u).trace=((∑ i : F,u.1 i/2:ℝ):ℂ) := by
    have h₀ : (ginibreFrameShear u).trace=0 := by simp only [Matrix.trace,Matrix.diag,ginibreFrameShear_diag,Finset.sum_const_zero]
    rw [ginibreFrameLinearPart,Matrix.trace_add,h₀,zero_add,Matrix.trace_diagonal,← Complex.ofReal_sum]
  have hp : (ginibreFrameLinearPart x).trace=(p:ℂ) := h x
  have hq : (ginibreFrameLinearPart y).trace=(q:ℂ) := h y
  simp only [L,crossoverCenterPhysicalPositiveLocalLinear,crossoverCenterPositiveCovarianceLinear,
    Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_neg,Matrix.trace_smul,Matrix.conjTranspose_neg,
    Matrix.trace_conjTranspose,smul_eq_mul,Complex.star_def,Complex.conj_ofReal,hp,hq]
  push_cast
  exact ⟨by ring,by ring,by ring,by ring⟩

end NHBandPoisson
