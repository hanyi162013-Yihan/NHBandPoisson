module

public import NHBandPoisson.JointPhaseEntryAction
public import NHBandPoisson.JointPhaseDetWeight

/-! The row and column rotations in the phase-averaging argument preserve
the projected Gaussian law, including the separate rotation of the
amplitude-output and transverse-input sector. -/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

def pathPhaseOutputRotation (ε : Fin (n+1) → ℂ) (p : PathPhaseSite W n) : ℂ :=
  if 2≤p.2.val then conj (ε p.1) else 1

def pathPhaseInputRotation (ε : Fin (n+1) → ℂ) (q : PathPhaseSite W n) : ℂ :=
  if q.2=0 then 1 else ε q.1

def pathPhaseTwoSidedRotation (ε : Fin (n+1) → ℂ) : PathPhaseEntryMultiplier W n :=
  fun p q ↦ pathPhaseOutputRotation ε p*pathPhaseInputRotation ε q

def pathPhaseMixedColumnRotation (ε : Fin (n+1) → ℂ) : PathPhaseEntryMultiplier W n :=
  fun p q ↦ if p.2=0 ∧ q.2≠0 then ε q.1 else 1

theorem nnnorm_pathPhaseOutputRotation (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖₊=1) (p : PathPhaseSite W n) :
    ‖pathPhaseOutputRotation ε p‖₊=1 := by
  unfold pathPhaseOutputRotation
  split
  · exact NNReal.eq (by simpa only [coe_nnnorm,Complex.norm_conj] using congrArg NNReal.toReal (hε p.1))
  · simp

theorem nnnorm_pathPhaseInputRotation (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖₊=1) (q : PathPhaseSite W n) :
    ‖pathPhaseInputRotation ε q‖₊=1 := by
  unfold pathPhaseInputRotation
  split <;> simp [hε]

theorem measurePreserving_pathPhaseTwoSidedRotation (σ : ℝ≥0) (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖₊=1) :
    MeasurePreserving (pathPhaseSampleEntryAction (pathPhaseTwoSidedRotation (W := W) ε))
      (pathPhaseNoiseLaw W n σ) (pathPhaseNoiseLaw W n σ) := by
  apply measurePreserving_pathPhaseSampleEntryAction σ
  intro p q
  simp only [pathPhaseTwoSidedRotation,nnnorm_mul,nnnorm_pathPhaseOutputRotation ε hε,
    nnnorm_pathPhaseInputRotation ε hε,mul_one]

theorem measurePreserving_pathPhaseMixedColumnRotation (σ : ℝ≥0) (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖₊=1) :
    MeasurePreserving (pathPhaseSampleEntryAction (pathPhaseMixedColumnRotation (W := W) ε))
      (pathPhaseNoiseLaw W n σ) (pathPhaseNoiseLaw W n σ) := by
  apply measurePreserving_pathPhaseSampleEntryAction σ
  intro p q
  unfold pathPhaseMixedColumnRotation
  split <;> simp [hε]

theorem pathPhaseProjectNoise_twoSidedRotation (u t : Fin (n+1) → ℝ) (ε : Fin (n+1) → ℂ) (H : PathPhaseMatrix W n) :
    pathPhaseProjectNoise u t (pathPhaseEntryAction (pathPhaseTwoSidedRotation ε) H)=
      pathPhaseEntryAction (pathPhaseTwoSidedRotation ε) (pathPhaseProjectNoise u t H) := by
  apply pathPhaseProjectNoise_entryAction
  · intro p q hp hq i
    simp [pathPhaseTwoSidedRotation,pathPhaseOutputRotation,pathPhaseInputRotation,hp,hq]
  · intro p q hp hq i
    simp [pathPhaseTwoSidedRotation,pathPhaseInputRotation,hq]

theorem pathPhaseProjectNoise_mixedColumnRotation (u t : Fin (n+1) → ℝ)
    (ε : Fin (n+1) → ℂ) (H : PathPhaseMatrix W n) :
    pathPhaseProjectNoise u t (pathPhaseEntryAction (pathPhaseMixedColumnRotation ε) H)=
      pathPhaseEntryAction (pathPhaseMixedColumnRotation ε) (pathPhaseProjectNoise u t H) := by
  apply pathPhaseProjectNoise_entryAction
  · intro p q hp hq i
    simp [pathPhaseMixedColumnRotation,hp,hq]
  · intro p q hp hq i
    simp [pathPhaseMixedColumnRotation,hp,hq]

end NHBandPoisson
