module

public import NHBandPoisson.CrossoverDeterminantStateSpace
public import NHBandPoisson.CrossoverArcRegularizedDeterminant

/-! An additive Hilbert--Schmidt perturbation of a finite determinant
can be discarded with an explicit trace correction. The estimate
also holds after eliminating a determinant-one state block. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

theorem crossoverDet_one_add_eq_det₂_mul_exp_trace {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) :
    ((1:Matrix I I ℂ)+A).det=crossoverFiniteDet₂ A*Complex.exp A.trace := by
  unfold crossoverFiniteDet₂
  rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

theorem norm_det_one_add_sub_exp_trace_mul_le {I : Type*} [Fintype I] [DecidableEq I]
    (A E : Matrix I I ℂ) :
    ‖((1:Matrix I I ℂ)+A+E).det-Complex.exp E.trace*((1:Matrix I I ℂ)+A).det‖≤
      Real.exp ((A+E).trace.re+2*(ginibreComplexFrobeniusSq A+ginibreComplexFrobeniusSq (A+E))+1)*
        Real.sqrt (ginibreComplexFrobeniusSq E) := by
  have hEq : ((1:Matrix I I ℂ)+A+E).det-Complex.exp E.trace*((1:Matrix I I ℂ)+A).det =
      Complex.exp (A+E).trace*(crossoverFiniteDet₂ (A+E)-crossoverFiniteDet₂ A) := by
    rw [add_assoc (1:Matrix I I ℂ),crossoverDet_one_add_eq_det₂_mul_exp_trace,
      crossoverDet_one_add_eq_det₂_mul_exp_trace,mul_sub,Matrix.trace_add,Complex.exp_add]
    ring
  rw [hEq,norm_mul,Complex.norm_exp]
  have h := norm_crossoverFiniteDet₂_sub_le A (A+E)
  rw [add_sub_cancel_left] at h
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem det_ginibreStateFeedback_eq {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℂ) (B : Matrix I J ℂ)
    (C S : Matrix J I ℂ) (M : Matrix J J ℂ) (hM : M.det=1) (hMS : M*S=C) :
    (Matrix.fromBlocks A (-B) C M).det=(A+B*S).det := by
  let D := Matrix.fromBlocks A (-B) C M
  let T := Matrix.fromBlocks (1:Matrix I I ℂ) (0:Matrix I J ℂ) (-S) (1:Matrix J J ℂ)
  have hT : T.det=1 := by
    simp only [T,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
  have hD : D*T=Matrix.fromBlocks (A+B*S) (-B) 0 M := by
    simp only [D,T,Matrix.fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,zero_add,
      Matrix.neg_mul,Matrix.mul_neg,neg_neg,add_neg_cancel,hMS]
  have hDet := congrArg Matrix.det hD
  simpa only [Matrix.det_mul,hT,mul_one,Matrix.det_fromBlocks_zero₂₁,hM,D] using hDet

theorem norm_det_one_add_state_feedback_perturbation_le
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A E : Matrix I I ℂ) (B : Matrix I J ℂ) (C S : Matrix J I ℂ) (M : Matrix J J ℂ)
    (hM : M.det=1) (hMS : M*S=C) :
    let T := Matrix.fromBlocks A (-B) C (M-1)
    let E₀ := Matrix.fromBlocks E (0:Matrix I J ℂ) (0:Matrix J I ℂ) (0:Matrix J J ℂ)
    ‖((1:Matrix I I ℂ)+A+B*S+E).det-Complex.exp E.trace*((1:Matrix I I ℂ)+A+B*S).det‖≤
      Real.exp ((T+E₀).trace.re+2*(ginibreComplexFrobeniusSq T+ginibreComplexFrobeniusSq (T+E₀))+1)*
        Real.sqrt (ginibreComplexFrobeniusSq E) := by
  intro T E₀
  have hA : (1:Matrix (I⊕J) (I⊕J) ℂ)+T=Matrix.fromBlocks (1+A) (-B) C M := by
    rw [← Matrix.fromBlocks_one]
    simp only [T,Matrix.fromBlocks_add,zero_add,add_sub_cancel]
  have hAE : (1:Matrix (I⊕J) (I⊕J) ℂ)+T+E₀=Matrix.fromBlocks (1+A+E) (-B) C M := by
    rw [hA]
    simp only [E₀,Matrix.fromBlocks_add,add_zero]
  have hTrace : E₀.trace=E.trace := by
    simp [E₀,Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type]
  have hHS : ginibreComplexFrobeniusSq E₀=ginibreComplexFrobeniusSq E := by
    change ginibreRectangularEnergy E₀=ginibreRectangularEnergy E
    rw [show E₀=Matrix.fromBlocks E (0:Matrix I J ℂ) (0:Matrix J I ℂ) (0:Matrix J J ℂ) from rfl,
      ginibreRectangularEnergy_fromBlocks]
    simp [ginibreRectangularEnergy]
  have h := norm_det_one_add_sub_exp_trace_mul_le T E₀
  rw [hAE,hA,hTrace,hHS,det_ginibreStateFeedback_eq _ _ _ _ _ hM hMS,
    det_ginibreStateFeedback_eq _ _ _ _ _ hM hMS] at h
  simpa only [add_right_comm (1+A) E] using h

end NHBandPoisson
