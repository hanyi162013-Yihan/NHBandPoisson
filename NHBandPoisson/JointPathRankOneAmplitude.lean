module

public import NHBandPoisson.JointPathAmplitudeSupport

/-! The normalized bond directions factor through the output and input
amplitude lines, and satisfy both homogeneous eigenline constraints. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathPhaseLeftEdgeVector (u : Fin (n+1) → ℝ) (e : Fin n) (i : Fin (n+1)) : ℂ :=
  pathEdgeDifferenceVector e i/(Real.sqrt (u i):ℂ)

theorem pathNormalizedAmplitudeEdge_eq_vecMulVec (u t : Fin (n+1) → ℝ) (e : Fin n) :
    pathNormalizedAmplitudeEdge u t e=
      Matrix.vecMulVec
        (fun i ↦ pathPhaseLeftEdgeVector u e i/(Real.sqrt (pathAmplitudeEdgeNormSq u t e):ℂ))
        (pathPhaseLeftEdgeVector t e) := by
  ext i j
  simp only [pathNormalizedAmplitudeEdge,Matrix.of_apply,pathEdgeBalanceMatrix,Matrix.vecMulVec_apply,
    pathPhaseLeftEdgeVector,pathAmplitudeEntryScale,div_div,div_mul_div_comm]
  congr 1
  ring

theorem dotProduct_pathPhaseLeftEdgeVector (u : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i) (e : Fin n) :
    (fun i ↦ (Real.sqrt (u i):ℂ)) ⬝ᵥ pathPhaseLeftEdgeVector u e=0 := by
  unfold dotProduct
  have h (i : Fin (n+1)) : (Real.sqrt (u i):ℂ)*pathPhaseLeftEdgeVector u e i=
      pathEdgeDifferenceVector e i := by
    rw [pathPhaseLeftEdgeVector,mul_comm,div_mul_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (hu i)).ne'
  simp only [h,sum_pathEdgeDifferenceVector]

theorem pathNormalizedAmplitudeEdge_mulVec (u t : Fin (n+1) → ℝ) (ht : ∀ i, 0<t i) (e : Fin n) :
    pathNormalizedAmplitudeEdge u t e *ᵥ (fun j ↦ (Real.sqrt (t j):ℂ))=0 := by
  rw [pathNormalizedAmplitudeEdge_eq_vecMulVec,Matrix.vecMulVec_mulVec,dotProduct_comm,
    dotProduct_pathPhaseLeftEdgeVector _ ht]
  simp

theorem vecMul_pathNormalizedAmplitudeEdge (u t : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i) (e : Fin n) :
    (fun i ↦ (Real.sqrt (u i):ℂ)) ᵥ* pathNormalizedAmplitudeEdge u t e=0 := by
  rw [pathNormalizedAmplitudeEdge_eq_vecMulVec,Matrix.vecMul_vecMulVec]
  have hDot : (fun i ↦ (Real.sqrt (u i):ℂ)) ⬝ᵥ
      (fun i ↦ pathPhaseLeftEdgeVector u e i/(Real.sqrt (pathAmplitudeEdgeNormSq u t e):ℂ))=0 := by
    unfold dotProduct
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div,← dotProduct,dotProduct_pathPhaseLeftEdgeVector _ hu,zero_div]
  rw [hDot,zero_smul]

theorem pathAmplitudeExpansion_mulVec (u t : Fin (n+1) → ℝ) (ht : ∀ i, 0<t i) (y : Fin n → ℂ) :
    pathAmplitudeExpansion u t y *ᵥ (fun j ↦ (Real.sqrt (t j):ℂ))=0 := by
  simp only [pathAmplitudeExpansion,Matrix.sum_mulVec,Matrix.smul_mulVec,pathNormalizedAmplitudeEdge_mulVec _ _ ht,
    smul_zero,Finset.sum_const_zero]

theorem vecMul_pathAmplitudeExpansion (u t : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i) (y : Fin n → ℂ) :
    (fun i ↦ (Real.sqrt (u i):ℂ)) ᵥ* pathAmplitudeExpansion u t y=0 := by
  simp only [pathAmplitudeExpansion,Matrix.vecMul_sum,Matrix.vecMul_smul,vecMul_pathNormalizedAmplitudeEdge _ _ hu,
    smul_zero,Finset.sum_const_zero]

end NHBandPoisson
