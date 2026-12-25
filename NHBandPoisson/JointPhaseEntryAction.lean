module

public import NHBandPoisson.JointPhaseProjectedNoise

/-! Entrywise circular phase actions commute with the mixed-sector
projection when they are constant along each projected row or column. -/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace NHBandPoisson

variable {W n : ℕ}

abbrev PathPhaseEntryMultiplier (W n : ℕ) := PathPhaseSite W n → PathPhaseSite W n → ℂ

def pathPhaseEntryAction (k : PathPhaseEntryMultiplier W n)
    (A : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) :
    Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ :=
  Matrix.of fun p q ↦ A p q*k p q

def pathPhaseSampleEntryAction (k : PathPhaseEntryMultiplier W n) (x : PathPhaseNoiseSample W n) :
    PathPhaseNoiseSample W n :=
  fun pq ↦ x pq*k pq.1 pq.2

theorem pathPhaseNoiseMatrix_sampleEntryAction (k : PathPhaseEntryMultiplier W n)
    (x : PathPhaseNoiseSample W n) :
    pathPhaseNoiseMatrix (pathPhaseSampleEntryAction k x)=pathPhaseEntryAction k (pathPhaseNoiseMatrix x) := rfl

theorem pathPhaseEntryAction_diagonal (a b : PathPhaseSite W n → ℂ)
    (A : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) :
    pathPhaseEntryAction (fun p q ↦ a p*b q) A=Matrix.diagonal a*A*Matrix.diagonal b := by
  ext p q
  simp only [pathPhaseEntryAction,Matrix.of_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

theorem pathPhaseNoiseColumnCorrection_entryAction (u : Fin (n+1) → ℝ) (k : PathPhaseEntryMultiplier W n)
    (H : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) (p q : PathPhaseSite W n)
    (hk : ∀ i, k (i,0) q=k p q) :
    pathPhaseNoiseColumnCorrection u (pathPhaseEntryAction k H) p q=
      pathPhaseNoiseColumnCorrection u H p q*k p q := by
  unfold pathPhaseNoiseColumnCorrection
  simp_rw [pathPhaseEntryAction,Matrix.of_apply,hk,← mul_assoc,← Finset.sum_mul]
  ring

theorem pathPhaseNoiseRowCorrection_entryAction (t : Fin (n+1) → ℝ) (k : PathPhaseEntryMultiplier W n)
    (H : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) (p q : PathPhaseSite W n)
    (hk : ∀ i, k p (i,0)=k p q) :
    pathPhaseNoiseRowCorrection t (pathPhaseEntryAction k H) p q=
      pathPhaseNoiseRowCorrection t H p q*k p q := by
  unfold pathPhaseNoiseRowCorrection
  simp_rw [pathPhaseEntryAction,Matrix.of_apply,hk,← mul_assoc,← Finset.sum_mul]
  ring

theorem pathPhaseProjectNoise_entryAction (u t : Fin (n+1) → ℝ) (k : PathPhaseEntryMultiplier W n)
    (H : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ)
    (hC : ∀ p q, p.2=0 → q.2≠0 → ∀ i, k (i,0) q=k p q)
    (hR : ∀ p q, p.2≠0 → q.2=0 → ∀ i, k p (i,0)=k p q) :
    pathPhaseProjectNoise u t (pathPhaseEntryAction k H)=pathPhaseEntryAction k (pathPhaseProjectNoise u t H) := by
  ext p q
  by_cases ha : OpenAdjacent p.1 q.1
  · by_cases hp : p.2=0
    · by_cases hq : q.2=0
      · simp [pathPhaseProjectNoise,pathPhaseEntryAction,ha,hp,hq]
      · have h := pathPhaseNoiseColumnCorrection_entryAction u k H p q (hC p q hp hq)
        simp only [pathPhaseEntryAction] at h
        simp [pathPhaseProjectNoise,pathPhaseEntryAction,ha,hp,hq,h,sub_mul]
    · by_cases hq : q.2=0
      · have h := pathPhaseNoiseRowCorrection_entryAction t k H p q (hR p q hp hq)
        simp only [pathPhaseEntryAction] at h
        simp [pathPhaseProjectNoise,pathPhaseEntryAction,ha,hp,hq,h,sub_mul]
      · simp [pathPhaseProjectNoise,pathPhaseEntryAction,ha,hp,hq]
  · simp [pathPhaseProjectNoise,pathPhaseEntryAction,ha]

theorem measurePreserving_pathPhaseSampleEntryAction (σ : ℝ≥0) (k : PathPhaseEntryMultiplier W n)
    (hk : ∀ p q, ‖k p q‖₊=1) :
    MeasurePreserving (pathPhaseSampleEntryAction k)
      (Measure.pi fun _ ↦ circularGaussian σ) (Measure.pi fun _ ↦ circularGaussian σ) := by
  unfold pathPhaseSampleEntryAction
  refine measurePreserving_pi (fun _ ↦ circularGaussian σ) (fun _ ↦ circularGaussian σ)
    (f := fun (pq : PathPhaseSite W n × PathPhaseSite W n) (x : ℂ) ↦ x*k pq.1 pq.2) ?_
  intro pq
  exact ⟨(continuous_id.mul continuous_const).measurable,circularGaussian_map_mul_unit σ _ (hk _ _)⟩

end NHBandPoisson
