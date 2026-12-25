module

public import NHBandPoisson.CrossoverCenterPhysicalSkewLocalTrace
public import NHBandPoisson.CrossoverCenterPositiveTraceSymmetry

/-! The physical triangular positive trace-log is the Hermitian mass
contraction plus a separate scalar lag contraction of the skew field. -/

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
local notation "G" => ginibreFlatAugmentedSiteEdge (l+1) 0
local notation "K" => G ⊗ₖ (1:P)

def crossoverCenterPhysicalPositiveCoefficient (x : J→X) : ℂ :=
  crossoverEdgeTraceLogCoefficient K (crossoverCenterPositiveMatrixLinear (ginibreFrameLinearPart ∘ x))
    (crossoverCenterSpatialCovariancePerturbation
      (fun i ↦ crossoverCenterPhysicalPositiveLocalQuadratic (x (prev i)) (x i)))

def crossoverCenterPositiveSkewTraceLogLag (h : J) : ℂ :=
  (if h=0 then G⁻¹ (.inr 1) (.inr 0)/36 else 0)-crossoverCenterPositiveSkewLag h/2

def crossoverCenterPositiveSkewTraceLog (U : J→M) : ℂ :=
  ((k+1:ℕ):ℂ)*∑ h : J,crossoverCenterPositiveSkewTraceLogLag h*∑ i : J,(U i*U (i+h)).trace

set_option maxHeartbeats 13500000 in
private theorem trace_crossoverCenterPhysicalPositiveSecond_sub_hermitian (x : J→X) :
    let Y := hermitianMatrixOfCoordinates ∘ x
    let U := crossoverCenterSkewPart ∘ ginibreFrameLinearPart ∘ x
    let Q i := crossoverCenterPhysicalPositiveLocalQuadratic (x (prev i)) (x i)
    let A i := crossoverCenterHermitianPositiveLocalQuadratic (Y (prev i)) (Y i)
    (K⁻¹*crossoverCenterSpatialCovariancePerturbation Q).trace-
      (K⁻¹*crossoverCenterSpatialCovariancePerturbation A).trace =
      ((k+1:ℕ):ℂ)*G⁻¹ (.inr 1) (.inr 0)*(∑ i : J,((U i)^2).trace)/36 := by
  intro Y U Q A
  have h (i : J) : (Q i).toBlocks₁₁.trace=(A i).toBlocks₁₁.trace ∧
      (Q i).toBlocks₂₂.trace=(A i).toBlocks₂₂.trace ∧
      (Q i).toBlocks₁₂.trace+(Q i).toBlocks₂₁.trace=
        (A i).toBlocks₁₂.trace+(A i).toBlocks₂₁.trace+((U (prev i))^2).trace/36 := by
    simpa only [Q,A,Y,U,crossoverCenterPhysicalPositiveLocalQuadratic,Function.comp_apply,
      ginibreFrameLinearPart_add_conjTranspose,crossoverCenterSkewPart] using
      trace_crossoverCenterPositiveCovarianceQuadratic_hermitian_skew
        (ginibreFrameLinearPart (x (prev i))) (ginibreFrameQuadraticPart (x (prev i)))
        (ginibreFrameLinearPart (x i)) (ginibreFrameQuadraticPart (x i))
        (trace_ginibreFrameQuadraticPart _) (trace_ginibreFrameQuadraticPart _)
  have hSum :
      (∑ i : J,((Q i).toBlocks₁₂.trace+(Q i).toBlocks₂₁.trace)) =
      (∑ i : J,((A i).toBlocks₁₂.trace+(A i).toBlocks₂₁.trace)) + (∑ i : J,((U i)^2).trace)/36 := by
    simp only [(h _).2.2,Finset.sum_add_distrib,← Finset.sum_div,
      Equiv.sum_comp prev (fun i ↦ ((U i)^2).trace)]
  unfold crossoverCenterSpatialCovariancePerturbation
  rw [trace_ginibreCenterInverse_mul_spatialEdge,trace_ginibreCenterInverse_mul_spatialEdge,
    ← ginibreCenterFlatInverse_edge_one_eq_neg_one]
  simp only [(h _).1,(h _).2.1]
  rw [show ∀ z a b c : ℂ, z+a*b+a*c=z+a*(b+c) by intros; ring,
    show ∀ z a b c : ℂ, z+a*b+a*c=z+a*(b+c) by intros; ring]
  simp only [← Finset.sum_add_distrib,hSum]
  ring

set_option maxHeartbeats 12000000 in
theorem crossoverCenterPhysicalPositiveCoefficient_eq_hermitian_add_skew (x : J→X) :
    let Y := hermitianMatrixOfCoordinates ∘ x
    let U := crossoverCenterSkewPart ∘ ginibreFrameLinearPart ∘ x
    crossoverCenterPhysicalPositiveCoefficient x =
      crossoverCenterHermitianPositiveLagCoefficient Y+crossoverCenterPositiveSkewTraceLog U := by
  intro Y U
  let B := crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • Y i)
  let C := crossoverCenterPositiveSkewLinear U
  have hH : (crossoverCenterHermitianPart ∘ ginibreFrameLinearPart ∘ x)=(fun i ↦ (1/2:ℂ) • Y i) := by
    funext i
    change (1/2:ℂ) • (ginibreFrameLinearPart (x i)+(ginibreFrameLinearPart (x i))ᴴ)=_
    rw [ginibreFrameLinearPart_add_conjTranspose]
    rfl
  have hB : crossoverCenterPositiveMatrixLinear (ginibreFrameLinearPart ∘ x)=B+C := by
    rw [crossoverCenterPositiveMatrixLinear_hermitian_skew,hH]
  have hCross : ((K⁻¹*B)*(K⁻¹*C)).trace=0 :=
    trace_ginibreCenterInverse_mul_hermitian_skew_pair x U
  have hSq : ((K⁻¹*(B+C))^2).trace=((K⁻¹*B)^2).trace+((K⁻¹*C)^2).trace := by
    simp only [pow_two,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,
      Matrix.trace_mul_comm (K⁻¹*C) (K⁻¹*B),hCross,add_zero,zero_add]
  have hQ := trace_crossoverCenterPhysicalPositiveSecond_sub_hermitian x
  change _ - (K⁻¹*crossoverCenterSpatialCovariancePerturbation
    (fun i ↦ crossoverCenterHermitianPositiveLocalQuadratic (Y (prev i)) (Y i))).trace =
    ((k+1:ℕ):ℂ)*G⁻¹ (.inr 1) (.inr 0)*(∑ i : J,((U i)^2).trace)/36 at hQ
  have hMass :
      crossoverEdgeTraceLogCoefficient K B (crossoverCenterSpatialCovariancePerturbation
        (fun i ↦ crossoverCenterHermitianPositiveLocalQuadratic (Y (prev i)) (Y i))) =
      crossoverCenterHermitianPositiveLagCoefficient Y :=
    crossoverEdgeTraceLogCoefficient_center_hermitian_positive_frame_eq_lag x
  rw [← hMass,crossoverCenterPhysicalPositiveCoefficient,hB]
  change crossoverEdgeTraceLogCoefficient K (B+C) _ =
    crossoverEdgeTraceLogCoefficient K B _+crossoverCenterPositiveSkewTraceLog U
  rw [crossoverEdgeTraceLogCoefficient,crossoverEdgeTraceLogCoefficient,hSq,
    show C=crossoverCenterPositiveSkewLinear U from rfl,trace_sq_ginibreCenterInverse_mul_positiveSkewLinear]
  rw [sub_eq_iff_eq_add.mp hQ]
  simp only [crossoverCenterPositiveSkewTraceLog,crossoverCenterPositiveSkewTraceLogLag,sub_mul,
    Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_zero,← pow_two]
  have hSum :
      (∑ h : J, crossoverCenterPositiveSkewLag h/2*∑ i : J, (U i*U (i+h)).trace)=
        (∑ h : J, crossoverCenterPositiveSkewLag h*∑ i : J, (U i*U (i+h)).trace)/2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hSum]
  ring

theorem crossoverCenterPositiveSkewTraceLog_of_closed (hl : 3≤l+1) (x : J→X)
    (hx : (∑ i,ginibreFrameLinearPart (x i))=0) :
    crossoverCenterPositiveSkewTraceLog (crossoverCenterSkewPart ∘ ginibreFrameLinearPart ∘ x)=0 := by
  have h := crossoverEdgeTraceLogCoefficient_center_triangular_tangent_reduction hl x hx
  change crossoverCenterPhysicalPositiveCoefficient x=_ at h
  rw [crossoverEdgeTraceLogCoefficient_center_hermitian_positive_frame_eq_lag x] at h
  have hSplit := crossoverCenterPhysicalPositiveCoefficient_eq_hermitian_add_skew x
  simp only [h] at hSplit
  exact (add_eq_left.mp hSplit.symm)

end NHBandPoisson
