module

public import NHBandPoisson.JointPhaseMixedColumns
public import NHBandPoisson.JointPhaseAmplitudeDiagonal
public import NHBandPoisson.JointPathRankOneAmplitude
public import NHBandPoisson.JointPathAmplitudeCoordinates

/-! Characterize the simultaneous kernel at aligned left and right lines. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def pathPhaseAmplitudePart (A : PathPhaseMatrix W n) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j ↦ A (i,0) (j,0)

theorem pathPhase_mulVec_aligned (A : PathPhaseMatrix W n) (v : Fin (n+1) → ℂ)
    (p : PathPhaseSite W n) :
    (A*ᵥpathPhaseLiftVector W v) p=∑ j,A p (j,0)*v j := by
  rw [Matrix.mulVec_apply,dotProduct,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_succ]
  simp [pathPhaseLiftVector]

theorem pathPhase_aligned_vecMul (A : PathPhaseMatrix W n) (v : Fin (n+1) → ℂ)
    (q : PathPhaseSite W n) :
    (pathPhaseLiftVector W v ᵥ*A) q=∑ i,v i*A (i,0) q := by
  rw [← Matrix.mulVec_transpose,pathPhase_mulVec_aligned]
  simp only [Matrix.transpose_apply,mul_comm]

theorem pathPhaseLiftMatrix_mulVec (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (v : Fin (n+1) → ℂ) :
    pathPhaseLiftMatrix W A*ᵥpathPhaseLiftVector W v=pathPhaseLiftVector W (A*ᵥv) := by
  funext p
  rw [pathPhase_mulVec_aligned]
  by_cases hp : p.2=0 <;>
    simp [pathPhaseLiftMatrix,pathPhaseLiftVector,hp,Matrix.mulVec,dotProduct]

theorem vecMul_pathPhaseLiftMatrix (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (v : Fin (n+1) → ℂ) :
    pathPhaseLiftVector W v ᵥ*pathPhaseLiftMatrix W A=pathPhaseLiftVector W (v ᵥ*A) := by
  funext q
  rw [pathPhase_aligned_vecMul]
  by_cases hq : q.2=0 <;>
    simp [pathPhaseLiftMatrix,pathPhaseLiftVector,hq,Matrix.vecMul,dotProduct]

theorem pathPhaseProjectNoise_transpose (u t : Fin (n+1) → ℝ) (H : PathPhaseMatrix W n) :
    (pathPhaseProjectNoise u t H)ᵀ=pathPhaseProjectNoise t u Hᵀ := by
  ext p q
  simp only [Matrix.transpose_apply]
  by_cases ha : OpenAdjacent p.1 q.1
  · have ha' : OpenAdjacent q.1 p.1 := openAdjacent_comm.mp ha
    by_cases hp : p.2=0 <;> by_cases hq : q.2=0 <;>
      simp [pathPhaseProjectNoise,ha,ha',hp,hq,pathPhaseNoiseColumnCorrection,pathPhaseNoiseRowCorrection]
  · have ha' : ¬OpenAdjacent q.1 p.1 := fun h ↦ ha (openAdjacent_comm.mp h)
    simp [pathPhaseProjectNoise,ha,ha']

theorem pathPhaseProjectNoise_left (u t : Fin (n+1) → ℝ) (hu : ∀ i,0<u i) (H : PathPhaseMatrix W n) :
    pathPhaseLiftVector W (pathPhaseAlignedAmplitude u) ᵥ*pathPhaseProjectNoise u t H=0 := by
  funext q
  rw [pathPhase_aligned_vecMul,Pi.zero_apply]
  by_cases hq : q.2=0
  · have he : q=(q.1,0) := Prod.ext rfl hq
    rw [he]
    simp only [pathPhaseProjectNoise_amplitude_zero,mul_zero,Finset.sum_const_zero]
  · exact pathPhaseProjectNoise_mixedColumn_constraint u t hu H q hq

theorem pathPhaseProjectNoise_right (u t : Fin (n+1) → ℝ) (ht : ∀ i,0<t i) (H : PathPhaseMatrix W n) :
    pathPhaseProjectNoise u t H*ᵥpathPhaseLiftVector W (pathPhaseAlignedAmplitude t)=0 := by
  rw [← Matrix.vecMul_transpose,pathPhaseProjectNoise_transpose,pathPhaseProjectNoise_left t u ht]

theorem pathPhaseProjectNoise_eq_transversePart (u t : Fin (n+1) → ℝ) (H : PathPhaseMatrix W n)
    (hS : ∀ p q,¬OpenAdjacent p.1 q.1 → H p q=0)
    (hL : pathPhaseLiftVector W (pathPhaseAlignedAmplitude u) ᵥ*H=0)
    (hR : H*ᵥpathPhaseLiftVector W (pathPhaseAlignedAmplitude t)=0) :
    pathPhaseProjectNoise u t H=H-pathPhaseLiftMatrix W (pathPhaseAmplitudePart H) := by
  have hcol (q : PathPhaseSite W n) :
      (∑ i∈Finset.univ.filter (fun i ↦ OpenAdjacent i q.1),
        (Real.sqrt (u i):ℂ)*H (i,0) q)=0 := by
    have h := congrFun hL q
    rw [pathPhase_aligned_vecMul,Pi.zero_apply] at h
    rw [← h,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : OpenAdjacent i q.1 <;> simp [hi,pathPhaseAlignedAmplitude,hS _ _]
  have hrow (p : PathPhaseSite W n) :
      (∑ j∈Finset.univ.filter (fun j ↦ OpenAdjacent j p.1),
        (Real.sqrt (t j):ℂ)*H p (j,0))=0 := by
    have h := congrFun hR p
    rw [pathPhase_mulVec_aligned,Pi.zero_apply] at h
    rw [← h,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : OpenAdjacent j p.1
    · simp [hj,pathPhaseAlignedAmplitude,mul_comm]
    · have hj' : ¬OpenAdjacent p.1 j := fun h ↦ hj (openAdjacent_comm.mp h)
      simp [hj,pathPhaseAlignedAmplitude,hS p (j,0) hj']
  ext p q
  by_cases ha : OpenAdjacent p.1 q.1 <;>
    by_cases hp : p.2=0 <;> by_cases hq : q.2=0 <;>
    simp [pathPhaseProjectNoise,pathPhaseLiftMatrix,pathPhaseAmplitudePart,pathPhaseNoiseColumnCorrection,
      pathPhaseNoiseRowCorrection,ha,hp,hq,hcol,hrow,hS _ _]
  all_goals
    have hp' : p=(p.1,0) := Prod.ext rfl hp
    have hq' : q=(q.1,0) := Prod.ext rfl hq
    conv_rhs => rw [hp',hq']
    simp

theorem pathPhaseAlignedKernel_eq_expansion (u t : Fin (n+1) → ℝ)
    (hu : ∀ i,0<u i) (ht : ∀ i,0<t i) (H : PathPhaseMatrix W n)
    (hS : ∀ p q,¬OpenAdjacent p.1 q.1 → H p q=0)
    (hL : pathPhaseLiftVector W (pathPhaseAlignedAmplitude u) ᵥ*H=0)
    (hR : H*ᵥpathPhaseLiftVector W (pathPhaseAlignedAmplitude t)=0) :
    ∃ y : Fin n → ℂ,
      H=pathPhaseLiftMatrix W (pathAmplitudeExpansion u t y)+pathPhaseProjectNoise u t H := by
  let A := pathPhaseAmplitudePart H
  have hSL (i j : Fin (n+1)) (h : ¬OpenAdjacent i j) : A i j=0 := hS (i,0) (j,0) h
  have hAL : pathPhaseAlignedAmplitude u ᵥ*A=0 := by
    funext j
    rw [Matrix.vecMul_apply,dotProduct,Pi.zero_apply]
    have h := congrFun hL (j,0)
    rwa [pathPhase_aligned_vecMul,Pi.zero_apply] at h
  have hAR : A*ᵥpathPhaseAlignedAmplitude t=0 := by
    funext i
    rw [Matrix.mulVec_apply,dotProduct,Pi.zero_apply]
    have h := congrFun hR (i,0)
    rwa [pathPhase_mulVec_aligned,Pi.zero_apply] at h
  have hA : A=pathAmplitudeExpansion u t (pathAmplitudeEdgeCoordinate u t A) :=
    pathAmplitude_eq_sum_normalizedEdges u t hu ht A hSL hAR hAL
  refine ⟨pathAmplitudeEdgeCoordinate u t A,?_⟩
  rw [pathPhaseProjectNoise_eq_transversePart u t H hS hL hR,← hA]
  change H=pathPhaseLiftMatrix W A+(H-pathPhaseLiftMatrix W A)
  abel

theorem pathPhaseAlignedKernel_expansion_left (u t : Fin (n+1) → ℝ) (hu : ∀ i,0<u i)
    (y : Fin n → ℂ) (H : PathPhaseMatrix W n) :
    pathPhaseLiftVector W (pathPhaseAlignedAmplitude u) ᵥ*
      (pathPhaseLiftMatrix W (pathAmplitudeExpansion u t y)+pathPhaseProjectNoise u t H)=0 := by
  have h : pathPhaseAlignedAmplitude u ᵥ*pathAmplitudeExpansion u t y=0 :=
    vecMul_pathAmplitudeExpansion u t hu y
  rw [Matrix.vecMul_add,vecMul_pathPhaseLiftMatrix,h,pathPhaseProjectNoise_left u t hu,add_zero]
  funext p
  by_cases h : p.2=0 <;> simp [pathPhaseLiftVector,h]

theorem pathPhaseAlignedKernel_expansion_right (u t : Fin (n+1) → ℝ) (ht : ∀ i,0<t i)
    (y : Fin n → ℂ) (H : PathPhaseMatrix W n) :
    (pathPhaseLiftMatrix W (pathAmplitudeExpansion u t y)+pathPhaseProjectNoise u t H)*ᵥ
      pathPhaseLiftVector W (pathPhaseAlignedAmplitude t)=0 := by
  have h : pathAmplitudeExpansion u t y*ᵥpathPhaseAlignedAmplitude t=0 :=
    pathAmplitudeExpansion_mulVec u t ht y
  rw [Matrix.add_mulVec,pathPhaseLiftMatrix_mulVec,h,pathPhaseProjectNoise_right u t ht,add_zero]
  funext p
  by_cases h : p.2=0 <;> simp [pathPhaseLiftVector,h]

end NHBandPoisson
