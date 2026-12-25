module

public import NHBandPoisson.JointPhaseDualAmplitudes

/-! The bond basis together with the aligned line, and its explicit
dual, give invertible amplitude coordinate changes. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathPhaseAmplitudeFrame (u : Fin (n+1) → ℝ) (c : Fin n → ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j ↦ Fin.lastCases (Real.sqrt (u i):ℂ) (fun e ↦ c e*pathPhaseLeftEdgeVector u e i) j

noncomputable def pathPhaseAmplitudeAnalysis (u : Fin (n+1) → ℝ) (c : Fin n → ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j ↦ Fin.lastCases ((Real.sqrt (u j):ℂ)/(∑ k, (u k:ℂ)))
    (fun e ↦ (c e)⁻¹*pathPhaseDualEdgeVector u e j) i

theorem sum_pathPhaseAlignedSquare (u : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i) :
    (∑ i, (Real.sqrt (u i):ℂ)*(Real.sqrt (u i):ℂ))=∑ i, (u i:ℂ) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hu i).le]

theorem pathPhaseAmplitudeAnalysis_mul_frame (u : Fin (n+1) → ℝ) (c : Fin n → ℂ)
    (hu : ∀ i, 0<u i) (hc : ∀ e, c e≠0) :
    pathPhaseAmplitudeAnalysis u c*pathPhaseAmplitudeFrame u c=1 := by
  have hμ : (∑ i, (u i:ℂ))≠0 := by
    rw [← Complex.ofReal_sum]
    exact Complex.ofReal_ne_zero.mpr (Finset.sum_pos (fun i _ ↦ hu i) Finset.univ_nonempty).ne'
  ext i j
  refine Fin.lastCases ?_ (fun e ↦ ?_) i <;> refine Fin.lastCases ?_ (fun f ↦ ?_) j
  · simp only [Matrix.mul_apply,pathPhaseAmplitudeAnalysis,pathPhaseAmplitudeFrame,Matrix.of_apply,
      Fin.lastCases_last,Matrix.one_apply_eq]
    simp_rw [div_mul_eq_mul_div,← Finset.sum_div,sum_pathPhaseAlignedSquare u hu]
    exact div_self hμ
  · simp only [Matrix.mul_apply,pathPhaseAmplitudeAnalysis,pathPhaseAmplitudeFrame,Matrix.of_apply,
      Fin.lastCases_last,Fin.lastCases_castSucc,Matrix.one_apply_ne (Ne.symm (Fin.castSucc_ne_last f))]
    have h (k : Fin (n+1)) : (Real.sqrt (u k):ℂ)/(∑ i, (u i:ℂ))*(c f*pathPhaseLeftEdgeVector u f k)=
        (c f/(∑ i, (u i:ℂ)))*((Real.sqrt (u k):ℂ)*pathPhaseLeftEdgeVector u f k) := by ring
    have hL := dotProduct_pathPhaseLeftEdgeVector u hu f
    unfold dotProduct at hL
    simp only [h,← Finset.mul_sum,hL,mul_zero]
  · simp only [Matrix.mul_apply,pathPhaseAmplitudeAnalysis,pathPhaseAmplitudeFrame,Matrix.of_apply,
      Fin.lastCases_castSucc,Fin.lastCases_last,Matrix.one_apply_ne (Fin.castSucc_ne_last e)]
    have hL := dotProduct_pathPhaseDualEdgeVector_line u hu e
    unfold dotProduct at hL
    simp only [mul_assoc,← Finset.mul_sum,hL,mul_zero]
  · simp only [Matrix.mul_apply,pathPhaseAmplitudeAnalysis,pathPhaseAmplitudeFrame,Matrix.of_apply,
      Fin.lastCases_castSucc,Matrix.one_apply,Fin.castSucc_inj]
    have h (k : Fin (n+1)) : (c e)⁻¹*pathPhaseDualEdgeVector u e k*(c f*pathPhaseLeftEdgeVector u f k)=
        ((c e)⁻¹*c f)*(pathPhaseDualEdgeVector u e k*pathPhaseLeftEdgeVector u f k) := by ring
    have hL := dotProduct_pathPhaseDualEdgeVector_edge u hu e f
    unfold dotProduct at hL
    simp only [h,← Finset.mul_sum,hL]
    by_cases hef : e=f
    · subst f
      simp [inv_mul_cancel₀ (hc e)]
    · simp [hef]

theorem det_pathPhaseAmplitudeAnalysis_ne_zero (u : Fin (n+1) → ℝ) (c : Fin n → ℂ)
    (hu : ∀ i, 0<u i) (hc : ∀ e, c e≠0) :
    (pathPhaseAmplitudeAnalysis u c).det≠0 := by
  have h := congrArg Matrix.det (pathPhaseAmplitudeAnalysis_mul_frame u c hu hc)
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro h0
  rw [h0,zero_mul] at h
  exact zero_ne_one h

end NHBandPoisson
