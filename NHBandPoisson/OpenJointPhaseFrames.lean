module

public import NHBandPoisson.JointBlockPhaseProfile
public import NHBandPoisson.JointConstraintRotatedGraph

/-! Put both projective lines into the canonical amplitude coordinates
inside the supported scalar chart. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

theorem openJointScalarPhaseFrames (hW : 0<W+2)
    (l r : Fin (OpenJointScalarCount (W+2) (n+1)+1) → ℂ) :
    let e := openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)
    let L := fun p ↦ conj (l (e.symm p))
    let R := r ∘ e.symm
    let u := blockMass L
    let t := blockMass R
    let w := pathPhaseBlockAngles L R
    (∀ j,0<u j) → (∀ j,0<t j) → (∀ j,‖w j‖<1) →
      ∃ V U : Fin (n+1) → Matrix (Fin (W+2)) (Fin (W+2)) ℂ,
      let A := openScalarBlockDiagonal hW (Nat.succ_pos n) V
      let Z := openScalarBlockDiagonal hW (Nat.succ_pos n) U
      (∀ j,(V j)ᴴ*V j=1) ∧ (∀ j,(U j)ᴴ*U j=1) ∧
      l ᵥ*A=pathPhaseLiftVector W (pathPhaseAlignedAmplitude u) ∘ e ∧
      Zᴴ*ᵥr=pathPhaseLiftVector W (pathPhaseAlignedAmplitude t) ∘ e ∧
      Aᴴ*Z=(pathPhaseAngleShift W w).submatrix e e := by
  intro e L R u t w hu ht hw
  obtain ⟨V,U,hV,hU,hVl,hUr,hVU⟩ := exists_pathPhaseBlockFrames L R hu ht hw
  refine ⟨V,U,hV,hU,?_,?_,?_⟩
  · let Q := diagonalBlockMatrix V
    have hRow : (l ∘ e.symm) ᵥ* Q=pathPhaseLiftVector W (pathPhaseAlignedAmplitude u) := by
      have hL (p : PathPhaseSite W n) :
          ((l ∘ e.symm) ᵥ* Q) p = conj ((Qᴴ*ᵥL) p) := by
        simp only [Matrix.vecMul,Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.conjTranspose_apply,
          Complex.star_def,Complex.conj_conj,L,Function.comp_apply]
        exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
      funext p
      rw [hL,hVl]
      by_cases h : p.2=0 <;> simp [pathPhaseLiftVector,pathPhaseAlignedAmplitude,u,h]
    change l ᵥ* Q.submatrix e e=_
    rw [Matrix.submatrix_vecMul_equiv,hRow]
  · change ((diagonalBlockMatrix U).submatrix e e)ᴴ*ᵥr=_
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mulVec_equiv]
    exact congrArg (fun f ↦ f ∘ e) hUr
  · change ((diagonalBlockMatrix V).submatrix e e)ᴴ*(diagonalBlockMatrix U).submatrix e e=_
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hVU]

theorem jointNormalizedConstraintVolume_open_eq_profile (hW : 0<W+2)
    (l r : Fin (OpenJointScalarCount (W+2) (n+1)+1) → ℂ) :
    let e := openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)
    let S := openJointScalarSupport hW (Nat.succ_pos n)
    let L := fun p ↦ conj (l (e.symm p))
    let R := r ∘ e.symm
    let u := blockMass L
    let t := blockMass R
    let w := pathPhaseBlockAngles L R
    (∀ j,0<u j) → (∀ j,0<t j) → (∀ j,‖w j‖<1) →
      jointNormalizedConstraintVolume S l r=
      jointNormalizedConstraintVolume S (pathPhaseLiftVector W (pathPhaseAlignedAmplitude u) ∘ e)
        (pathPhaseLiftVector W (pathPhaseAlignedAmplitude t) ∘ e) := by
  intro e S L R u t w hu ht hw
  obtain ⟨V,U,hV,hU,hL,hR,_⟩ := openJointScalarPhaseFrames hW l r hu ht hw
  have h := trace_adjugate_jointFullConstraintGram_open_rotation hW (Nat.succ_pos n) V U hV hU l r
  dsimp only at h
  rw [hL,hR] at h
  unfold jointNormalizedConstraintVolume
  rw [h]

end NHBandPoisson
