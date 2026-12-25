module

public import NHBandPoisson.JointPhaseMixedColumns
public import NHBandPoisson.JointPhaseDualAmplitudes

/-! In the left dual amplitude frame, every mixed column occupies only
its two incident edge rows and has zero aligned-line coordinate. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def pathPhaseNonamplitudeSample (W : ℕ) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (w : Fin (n+1) → ℂ) (x : PathPhaseNoiseSample W n) : PathPhaseMatrix W n :=
  (-z) • pathPhaseTransverseMean W u t w+pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)

theorem pathPhaseNonamplitudeSample_amplitude_zero (u t : Fin (n+1) → ℝ) (z : ℂ)
    (w : Fin (n+1) → ℂ) (x : PathPhaseNoiseSample W n) (i j : Fin (n+1)) :
    pathPhaseNonamplitudeSample W u t z w x (i,0) (j,0)=0 := by
  simp [pathPhaseNonamplitudeSample,pathPhaseTransverseMean_amplitude_zero,pathPhaseProjectNoise_amplitude_zero]

theorem pathPhaseNonamplitudeSample_mixedColumn_supported (u t : Fin (n+1) → ℝ) (z : ℂ)
    (w : Fin (n+1) → ℂ) (x : PathPhaseNoiseSample W n) (i : Fin (n+1)) (q : PathPhaseSite W n)
    (hq : q.2≠0) (h : ¬OpenAdjacent i q.1) :
    pathPhaseNonamplitudeSample W u t z w x (i,0) q=0 := by
  simp only [pathPhaseNonamplitudeSample,Matrix.add_apply,Matrix.smul_apply,
    pathPhaseTransverseMean_mixedColumn_supported u t w i q hq h,
    pathPhaseProjectNoise_supported u t (pathPhaseNoiseMatrix x) (i,0) q h,smul_zero,add_zero]

theorem pathPhaseNonamplitudeSample_mixedColumn_constraint (u t : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i) (z : ℂ)
    (w : Fin (n+1) → ℂ) (x : PathPhaseNoiseSample W n) (q : PathPhaseSite W n) (hq : q.2≠0) :
    (∑ i, (Real.sqrt (u i):ℂ)*pathPhaseNonamplitudeSample W u t z w x (i,0) q)=0 := by
  simp only [pathPhaseNonamplitudeSample,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    mul_add,Finset.sum_add_distrib,mul_left_comm (↑(Real.sqrt (u _))) (-z),← Finset.mul_sum,
    pathPhaseTransverseMean_mixedColumn_constraint u t hu w q hq,
    pathPhaseProjectNoise_mixedColumn_constraint u t hu (pathPhaseNoiseMatrix x) q hq,mul_zero,add_zero]

theorem pathPhaseAmplitudeAnalysis_mixedOutput_last (u : Fin (n+1) → ℝ) (c : Fin n → ℂ)
    (H : PathPhaseMatrix W n) (q : PathPhaseTransverseSite W n)
    (hL : (∑ i, (Real.sqrt (u i):ℂ)*H (i,0) (q.1,q.2.succ))=0) :
    (pathPhaseAmplitudeAnalysis u c*pathPhaseSplitMixedOutput H) (Fin.last n) q=0 := by
  simp only [Matrix.mul_apply,pathPhaseAmplitudeAnalysis,Matrix.of_apply,Fin.lastCases_last,
    pathPhaseSplitMixedOutput,div_mul_eq_mul_div,← Finset.sum_div,hL,zero_div]

theorem pathPhaseAmplitudeAnalysis_mixedOutput_near (u : Fin (n+1) → ℝ) (c : Fin n → ℂ)
    (H : PathPhaseMatrix W n) (e : Fin n) (q : PathPhaseTransverseSite W n)
    (hS : ∀ i, ¬OpenAdjacent i q.1 → H (i,0) (q.1,q.2.succ)=0)
    (hL : (∑ i, (Real.sqrt (u i):ℂ)*H (i,0) (q.1,q.2.succ))=0)
    (hE : (pathPhaseAmplitudeAnalysis u c*pathPhaseSplitMixedOutput H) e.castSucc q≠0) :
    q.1=e.castSucc ∨ q.1=e.succ := by
  by_contra hFar
  have hDot := dotProduct_pathPhaseDualEdgeVector_incident u q.1
    (fun i ↦ H (i,0) (q.1,q.2.succ)) (fun i hi ↦ hS i (fun ha ↦ hi (openAdjacent_comm.mp ha))) hL e
  unfold dotProduct at hDot
  have h₁ : q.1≠e.castSucc := fun he ↦ hFar (Or.inl he)
  have h₂ : q.1≠e.succ := fun he ↦ hFar (Or.inr he)
  simp only [h₁,h₂,ite_false] at hDot
  apply hE
  simp only [Matrix.mul_apply,pathPhaseAmplitudeAnalysis,Matrix.of_apply,Fin.lastCases_castSucc,
    pathPhaseSplitMixedOutput,mul_assoc,← Finset.mul_sum,hDot,mul_zero]

end NHBandPoisson
