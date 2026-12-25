module

public import NHBandPoisson.JointPhaseProjection
public import NHBandPoisson.JointPathRankOneAmplitude

/-! The projected vertex mean is a sum of three explicitly supported
rank-one directions. The first local basis vector is the amplitude
coordinate and the second is the special transverse coordinate. -/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

abbrev PathPhaseSite (W n : ℕ) := Site (W+2) (n+1)

def pathPhaseSpecialVector (W : ℕ) (j : Fin (n+1)) : PathPhaseSite W n → ℂ :=
  Pi.single (j,1) 1

def pathPhaseLiftVector (W : ℕ) (u : Fin (n+1) → ℂ) : PathPhaseSite W n → ℂ :=
  fun p ↦ if p.2=0 then u p.1 else 0

noncomputable def pathPhaseProjectedCornerVector (W : ℕ) (u : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    PathPhaseSite W n → ℂ :=
  pathPhaseLiftVector W (fun i ↦ pathAngleProjectedMatrix u (Pi.single j 1) i j)

noncomputable def pathPhaseVertexColumn (W : ℕ) (u : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ :=
  Matrix.vecMulVec (pathPhaseProjectedCornerVector W u j) (pathPhaseSpecialVector W j)

noncomputable def pathPhaseVertexRow (W : ℕ) (t : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ :=
  Matrix.vecMulVec (pathPhaseSpecialVector W j) (pathPhaseProjectedCornerVector W t j)

def pathPhaseVertexDiagonal (W : ℕ) (j : Fin (n+1)) :
    Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ :=
  Matrix.vecMulVec (pathPhaseSpecialVector W j) (pathPhaseSpecialVector W j)

def pathPhaseFixedMean (W n : ℕ) :
    Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ :=
  Matrix.diagonal fun p ↦ if 2≤p.2.val then 1 else 0

noncomputable def pathPhaseVertexMean (W : ℕ) (u t : Fin (n+1) → ℝ) (j : Fin (n+1))
    (w : ℂ) (r : ℝ) : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ :=
  (r:ℂ) • pathPhaseVertexColumn W u j+(r:ℂ) • pathPhaseVertexRow W t j-
    conj w • pathPhaseVertexDiagonal W j

noncomputable def pathPhaseTransverseMean (W : ℕ) (u t : Fin (n+1) → ℝ) (w : Fin (n+1) → ℂ) :
    Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ :=
  pathPhaseFixedMean W n+∑ j, pathPhaseVertexMean W u t j (w j) (Real.sqrt (1-‖w j‖^2))

def pathPhaseLiftMatrix (W : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ :=
  Matrix.of fun p q ↦ if p.2=0 ∧ q.2=0 then A p.1 q.1 else 0

theorem pathPhaseLiftMatrix_vecMulVec (W : ℕ) (a b : Fin (n+1) → ℂ) :
    pathPhaseLiftMatrix W (Matrix.vecMulVec a b)=
      Matrix.vecMulVec (pathPhaseLiftVector W a) (pathPhaseLiftVector W b) := by
  ext p q
  by_cases hp : p.2=0 <;> by_cases hq : q.2=0 <;>
    simp [pathPhaseLiftMatrix,pathPhaseLiftVector,Matrix.vecMulVec_apply,hp,hq]

theorem pathPhaseTransverseMean_update (W : ℕ) (u t : Fin (n+1) → ℝ) (w : Fin (n+1) → ℂ)
    (j : Fin (n+1)) (w' : ℂ) :
    pathPhaseTransverseMean W u t (Function.update w j w')=
      pathPhaseFixedMean W n+
        (∑ k∈Finset.univ.erase j, pathPhaseVertexMean W u t k (w k) (Real.sqrt (1-‖w k‖^2)))+
        pathPhaseVertexMean W u t j w' (Real.sqrt (1-‖w'‖^2)) := by
  unfold pathPhaseTransverseMean
  let f (k : Fin (n+1)) := pathPhaseVertexMean W u t k (Function.update w j w' k)
    (Real.sqrt (1-‖Function.update w j w' k‖^2))
  change pathPhaseFixedMean W n+(∑ k, f k)=_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),← add_assoc,show
    f j=pathPhaseVertexMean W u t j w' (Real.sqrt (1-‖w'‖^2)) by simp [f]]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp [f,Function.update_of_ne (Finset.mem_erase.mp hk).1]

end NHBandPoisson
