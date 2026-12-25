module

public import NHBandPoisson.JointPhaseRephaseDetWeight
public import NHBandPoisson.JointPhaseAmplitudeFrame
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Separate the amplitude and transverse coordinates of a path site. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W n : ℕ}

abbrev PathPhaseTransverseSite (W n : ℕ) := Site (W+1) (n+1)
abbrev PathPhaseSplitSite (W n : ℕ) := Fin (n+1) ⊕ PathPhaseTransverseSite W n

def pathPhaseSplitSiteEquiv (W n : ℕ) : PathPhaseSite W n ≃ PathPhaseSplitSite W n where
  toFun p := Fin.cases (.inl p.1) (fun a ↦ .inr (p.1,a)) p.2
  invFun p := p.elim (fun j ↦ (j,0)) (fun j ↦ (j.1,j.2.succ))
  left_inv p := by
    obtain ⟨j,a⟩ := p
    refine Fin.cases ?_ (fun a ↦ ?_) a <;> simp
  right_inv p := by
    rcases p with j | j
    · simp
    · obtain ⟨j,a⟩ := j
      simp

def pathPhaseSplitMatrix (A : PathPhaseMatrix W n) :
    Matrix (PathPhaseSplitSite W n) (PathPhaseSplitSite W n) ℂ :=
  A.submatrix (pathPhaseSplitSiteEquiv W n).symm (pathPhaseSplitSiteEquiv W n).symm

@[simp] theorem pathPhaseSplitSiteEquiv_symm_amplitude (j : Fin (n+1)) :
    (pathPhaseSplitSiteEquiv W n).symm (.inl j)=(j,0) := rfl

@[simp] theorem pathPhaseSplitSiteEquiv_symm_transverse (j : PathPhaseTransverseSite W n) :
    (pathPhaseSplitSiteEquiv W n).symm (.inr j)=(j.1,j.2.succ) := rfl

theorem det_pathPhaseSplitMatrix (A : PathPhaseMatrix W n) : (pathPhaseSplitMatrix A).det=A.det :=
  Matrix.det_submatrix_equiv_self _ _

theorem pathPhaseSplitMatrix_add (A B : PathPhaseMatrix W n) :
    pathPhaseSplitMatrix (A+B)=pathPhaseSplitMatrix A+pathPhaseSplitMatrix B := rfl

theorem pathPhaseSplitMatrix_lift (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    pathPhaseSplitMatrix (pathPhaseLiftMatrix W A)=
      Matrix.fromBlocks A 0 0 (0 : Matrix (PathPhaseTransverseSite W n) (PathPhaseTransverseSite W n) ℂ) := by
  ext p q
  rcases p with p | p <;> rcases q with q | q <;>
    simp [pathPhaseSplitMatrix,pathPhaseLiftMatrix]

def pathPhaseSplitMixedOutput (H : PathPhaseMatrix W n) :
    Matrix (Fin (n+1)) (PathPhaseTransverseSite W n) ℂ :=
  Matrix.of fun p q ↦ H (p,0) (q.1,q.2.succ)

def pathPhaseSplitMixedInput (H : PathPhaseMatrix W n) :
    Matrix (PathPhaseTransverseSite W n) (Fin (n+1)) ℂ :=
  Matrix.of fun p q ↦ H (p.1,p.2.succ) (q,0)

def pathPhaseSplitTransverse (H : PathPhaseMatrix W n) :
    Matrix (PathPhaseTransverseSite W n) (PathPhaseTransverseSite W n) ℂ :=
  Matrix.of fun p q ↦ H (p.1,p.2.succ) (q.1,q.2.succ)

theorem pathPhaseSplitMatrix_mixedColumnRotation (H : PathPhaseMatrix W n) (ε : Fin (n+1) → ℂ)
    (hA : ∀ p q : Fin (n+1), H (p,0) (q,0)=0) :
    pathPhaseSplitMatrix (pathPhaseEntryAction (pathPhaseMixedColumnRotation ε) H)=
      Matrix.fromBlocks 0 ((pathPhaseSplitMixedOutput H)*Matrix.diagonal (fun q ↦ ε q.1))
        (pathPhaseSplitMixedInput H) (pathPhaseSplitTransverse H) := by
  ext p q
  rcases p with p | p <;> rcases q with q | q <;>
    simp [pathPhaseSplitMatrix,pathPhaseEntryAction,pathPhaseMixedColumnRotation,
      pathPhaseSplitMixedOutput,pathPhaseSplitMixedInput,pathPhaseSplitTransverse,hA,Matrix.mul_diagonal]

end NHBandPoisson
