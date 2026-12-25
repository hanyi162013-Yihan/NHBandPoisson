module

public import NHBandPoisson.JointPhaseGibbsMoments
public import NHBandPoisson.JointPhasePrefixAngles
public import NHBandPoisson.OpenTridiagonalSums

/-! Group the interleaved energy by vertex phase. The grouped matrix
is Hermitian with ordinary nearest-neighbor support. -/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

def pathPhaseCoordinateVertex (i : Fin (2*n+1)) : Fin (n+1) :=
  ⟨i.val/2,by have := i.isLt; omega⟩

@[simp] theorem pathPhaseCoordinateVertex_vertex (j : Fin (n+1)) :
    pathPhaseCoordinateVertex (pathPhaseVertexIndex j)=j := by
  apply Fin.ext
  simp [pathPhaseCoordinateVertex,pathPhaseVertexIndex]

@[simp] theorem pathPhaseCoordinateVertex_edge (e : Fin n) :
    pathPhaseCoordinateVertex (pathPhaseEdgeIndex e)=e.castSucc := by
  apply Fin.ext
  simp only [pathPhaseCoordinateVertex,pathPhaseEdgeIndex,Fin.val_castSucc]
  omega

theorem openAdjacent_pathPhaseCoordinateVertex_of_band (i k : Fin (2*n+1)) (h : openBlockDistance i k≤2) :
    OpenAdjacent (pathPhaseCoordinateVertex i) (pathPhaseCoordinateVertex k) := by
  unfold OpenAdjacent
  simp only [Fin.ext_iff,pathPhaseCoordinateVertex]
  unfold openBlockDistance at h
  omega

def pathPhaseRotateCoordinates (ε : Fin (n+1) → ℂ) (g : Fin (2*n+1) → ℂ) : Fin (2*n+1) → ℂ :=
  fun i ↦ ε (pathPhaseCoordinateVertex i)*g i

def pathPhaseGroupMatrix (g : Fin (2*n+1) → ℂ) : Matrix (Fin (2*n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j ↦ if pathPhaseCoordinateVertex i=j then g i else 0

def pathPhaseGroupedQuadratic (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℂ) (g : Fin (2*n+1) → ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  (pathPhaseGroupMatrix g)ᴴ*A*pathPhaseGroupMatrix g

theorem pathPhaseGroupMatrix_mulVec (g : Fin (2*n+1) → ℂ) (ε : Fin (n+1) → ℂ) :
    pathPhaseGroupMatrix g *ᵥ ε=pathPhaseRotateCoordinates ε g := by
  funext i
  simp only [Matrix.mulVec,dotProduct,pathPhaseGroupMatrix,Matrix.of_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,pathPhaseRotateCoordinates]
  exact mul_comm _ _

theorem phaseQuadraticEnergy_pathPhaseRotateCoordinates (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℂ)
    (g : Fin (2*n+1) → ℂ) (ε : Fin (n+1) → ℂ) :
    phaseQuadraticEnergy A (pathPhaseRotateCoordinates ε g)=
      phaseQuadraticEnergy (pathPhaseGroupedQuadratic A g) ε := by
  rw [← pathPhaseGroupMatrix_mulVec]
  unfold phaseQuadraticEnergy pathPhaseGroupedQuadratic
  simp only [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

theorem isHermitian_pathPhaseGroupedQuadratic (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℂ)
    (hA : A.IsHermitian) (g : Fin (2*n+1) → ℂ) :
    (pathPhaseGroupedQuadratic A g).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul _ hA

theorem pathPhaseGroupedQuadratic_apply (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℂ)
    (g : Fin (2*n+1) → ℂ) (j k : Fin (n+1)) :
    pathPhaseGroupedQuadratic A g j k=
      ∑ i, ∑ l, if pathPhaseCoordinateVertex i=j ∧ pathPhaseCoordinateVertex l=k then conj (g i)*A i l*g l else 0 := by
  rw [pathPhaseGroupedQuadratic,Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Finset.mul_sum,Matrix.conjTranspose_apply,pathPhaseGroupMatrix,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  by_cases h₁ : pathPhaseCoordinateVertex i=j <;> by_cases h₂ : pathPhaseCoordinateVertex l=k <;>
    simp [h₁,h₂,mul_assoc]

theorem pathPhaseGroupedQuadratic_supported (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℂ)
    (hA : ∀ i k, A i k≠0 → openBlockDistance i k≤2) (g : Fin (2*n+1) → ℂ) (j k : Fin (n+1))
    (hjk : ¬OpenAdjacent j k) :
    pathPhaseGroupedQuadratic A g j k=0 := by
  rw [pathPhaseGroupedQuadratic_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro l _
  by_cases h : pathPhaseCoordinateVertex i=j ∧ pathPhaseCoordinateVertex l=k
  · have hZ : A i l=0 := by
      by_contra ha
      exact hjk (h.1 ▸ h.2 ▸ openAdjacent_pathPhaseCoordinateVertex_of_band i l (hA i l ha))
    simp [h,hZ]
  · simp [h]

end NHBandPoisson
