module

public import NHBandPoisson.JointPhaseRephaseMean

/-! The rotated determinant moment is obtained by rotating only the
amplitude-output mixed columns of a fixed projected Gaussian sample. -/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace NHBandPoisson

variable {W n : ℕ}

theorem pathPhaseEntryAction_twoSided_liftMatrix (ε : Fin (n+1) → ℂ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    pathPhaseEntryAction (pathPhaseTwoSidedRotation ε) (pathPhaseLiftMatrix W A)=pathPhaseLiftMatrix W A := by
  refine (pathPhaseEntryAction_eq_smul _ _ (1:ℂ) ?_).trans (one_smul _ _)
  intro p q h
  have hpq : p.2=0 ∧ q.2=0 := by
    by_contra he
    exact h (by simp [pathPhaseLiftMatrix,he])
  simp [pathPhaseTwoSidedRotation,pathPhaseInputRotation,pathPhaseOutputRotation,hpq.1,hpq.2]

theorem norm_det_pathPhaseEntryAction_twoSided (ε : Fin (n+1) → ℂ)
    (hε : ∀ j, ‖ε j‖₊=1) (A : PathPhaseMatrix W n) :
    ‖(pathPhaseEntryAction (pathPhaseTwoSidedRotation ε) A).det‖=‖A.det‖ := by
  have hRow (p : PathPhaseSite W n) : ‖pathPhaseOutputRotation ε p‖=1 :=
    congrArg NNReal.toReal (nnnorm_pathPhaseOutputRotation ε hε p)
  have hCol (p : PathPhaseSite W n) : ‖pathPhaseInputRotation ε p‖=1 :=
    congrArg NNReal.toReal (nnnorm_pathPhaseInputRotation ε hε p)
  change ‖(pathPhaseEntryAction (fun p q ↦ pathPhaseOutputRotation ε p*pathPhaseInputRotation ε q) A).det‖=_
  rw [pathPhaseEntryAction_diagonal]
  simp only [Matrix.det_mul,Matrix.det_diagonal,
    norm_mul,norm_prod,hRow,hCol,Finset.prod_const_one,one_mul,mul_one]

theorem integral_det_fourth_pathPhaseProjectNoise_action (σ : ℝ≥0) (u t : Fin (n+1) → ℝ)
    (M : PathPhaseMatrix W n) (k : PathPhaseEntryMultiplier W n)
    (hk : MeasurePreserving (pathPhaseSampleEntryAction k)
      (pathPhaseNoiseLaw W n σ) (pathPhaseNoiseLaw W n σ))
    (hProj : ∀ H, pathPhaseProjectNoise u t (pathPhaseEntryAction k H)=
      pathPhaseEntryAction k (pathPhaseProjectNoise u t H)) :
    (∫ x, ‖(M+pathPhaseEntryAction k (pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x))).det‖^4
      ∂pathPhaseNoiseLaw W n σ)=
    ∫ x, ‖(M+pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)).det‖^4
      ∂pathPhaseNoiseLaw W n σ := by
  let F (x : PathPhaseNoiseSample W n) := ‖(M+pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)).det‖^4
  have hF : AEStronglyMeasurable F (pathPhaseNoiseLaw W n σ) :=
    (integrable_det_pow_pathPhaseProjectNoise σ u t M 4).aestronglyMeasurable
  simp only [← hProj,← pathPhaseNoiseMatrix_sampleEntryAction]
  have h : (∫ x, F (pathPhaseSampleEntryAction k x) ∂pathPhaseNoiseLaw W n σ)=
      ∫ x, F x ∂pathPhaseNoiseLaw W n σ := by
    rw [← integral_map hk.measurable.aemeasurable (hk.map_eq.symm ▸ hF),hk.map_eq]
  exact h

theorem pathPhaseDetWeight_rotate (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (w ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖₊=1) :
    pathPhaseDetWeight W σ u t z A (fun j ↦ ε j*w j)=
      ∫ x, ‖(pathPhaseLiftMatrix W A+
        pathPhaseEntryAction (pathPhaseMixedColumnRotation ε)
          ((-z) • pathPhaseTransverseMean W u t w+pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x))).det‖^4
        ∂pathPhaseNoiseLaw W n σ := by
  let R := pathPhaseTwoSidedRotation (W := W) ε
  let E := pathPhaseMixedColumnRotation (W := W) ε
  let M := pathPhaseLiftMatrix W A+(-z) • pathPhaseEntryAction E (pathPhaseTransverseMean W u t w)
  let H (x : PathPhaseNoiseSample W n) := pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)
  calc
    _ = ∫ x, ‖(M+pathPhaseEntryAction R (H x)).det‖^4 ∂pathPhaseNoiseLaw W n σ := by
      apply integral_congr_ae
      refine ae_of_all _ (fun x ↦ ?_)
      change ‖(pathPhaseLiftMatrix W A+(-z) • pathPhaseTransverseMean W u t (fun j ↦ ε j*w j)+H x).det‖^4=_
      rw [← norm_det_pathPhaseEntryAction_twoSided ε hε
        (pathPhaseLiftMatrix W A+(-z) • pathPhaseTransverseMean W u t (fun j ↦ ε j*w j)+H x)]
      simp only [pathPhaseEntryAction_add,pathPhaseEntryAction_smul,pathPhaseEntryAction_twoSided_liftMatrix,
        pathPhaseEntryAction_transverseMean_rotation ε hε,R,M,E]
    _ = ∫ x, ‖(M+H x).det‖^4 ∂pathPhaseNoiseLaw W n σ :=
      integral_det_fourth_pathPhaseProjectNoise_action σ u t M R
        (measurePreserving_pathPhaseTwoSidedRotation σ ε hε) (pathPhaseProjectNoise_twoSidedRotation u t ε)
    _ = ∫ x, ‖(M+pathPhaseEntryAction E (H x)).det‖^4 ∂pathPhaseNoiseLaw W n σ :=
      (integral_det_fourth_pathPhaseProjectNoise_action σ u t M E
        (measurePreserving_pathPhaseMixedColumnRotation σ ε hε)
        (pathPhaseProjectNoise_mixedColumnRotation u t ε)).symm
    _ = _ := by
      simp only [M,H,E,pathPhaseEntryAction_add,pathPhaseEntryAction_smul,add_assoc]

end NHBandPoisson
