module

public import NHBandPoisson.JointPhaseProjection

/-! Orthogonal decomposition and cancellation of the left mass ratio
in the Gaussian energy of Appendix E.2. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

theorem pathAngleNormalMatrix_orthogonal (u : Fin n → ℝ) (w : Fin n → ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hSupp : ∀ i j, ¬OpenAdjacent i j → A i j=0)
    (hL : (fun i ↦ (Real.sqrt (u i):ℂ)) ᵥ*A=0) (j : Fin n) :
    (∑ i, conj (A i j)*pathAngleNormalMatrix u w i j)=0 := by
  let b := pathAngleNormalCoefficient u w j
  have hSum := congrFun hL j
  change (∑ i, (Real.sqrt (u i):ℂ)*A i j)=0 at hSum
  calc
    _ = (∑ i, conj ((Real.sqrt (u i):ℂ)*A i j))*b := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : OpenAdjacent i j
      · simp only [pathAngleNormalMatrix,Matrix.of_apply,ite_eq_left h,map_mul,Complex.conj_ofReal,b]
        ring
      · simp [hSupp i j h]
    _ = 0 := by rw [← map_sum,hSum,map_zero,zero_mul]

theorem sq_norm_add_smul_pathAngleNormalMatrix (u : Fin n → ℝ) (w : Fin n → ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hSupp : ∀ i j, ¬OpenAdjacent i j → A i j=0)
    (hL : (fun i ↦ (Real.sqrt (u i):ℂ)) ᵥ*A=0) (z : ℂ) :
    ‖A+z • pathAngleNormalMatrix u w‖^2=‖A‖^2+‖z‖^2*‖pathAngleNormalMatrix u w‖^2 := by
  let N := pathAngleNormalMatrix u w
  have hCross (j : Fin n) : (∑ i, conj (A i j)*(z*N i j))=0 := by
    calc
      _ = z*(∑ i, conj (A i j)*N i j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = 0 := by rw [pathAngleNormalMatrix_orthogonal u w A hSupp hL,mul_zero]
  have hPt (x y : ℂ) :
      ‖x+y‖^2=‖x‖^2+2*(conj x*y).re+‖y‖^2 := by
    change ‖x+y‖^2=‖x‖^2+2*RCLike.re (conj x*y)+‖y‖^2
    simpa only [RCLike.inner_apply'] using (norm_add_sq (𝕜 := ℂ) x y)
  unfold N at hCross
  simp only [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,hPt,norm_mul,mul_pow,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Complex.re_sum,hCross,Complex.zero_re,mul_zero,Finset.sum_const_zero,add_zero]

theorem sq_norm_add_smul_pathAngleDiagonal (u : Fin n → ℝ) (hu : ∀ i, 0<u i) (w : Fin n → ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hSupp : ∀ i j, ¬OpenAdjacent i j → A i j=0)
    (hL : (fun i ↦ (Real.sqrt (u i):ℂ)) ᵥ*A=0) (z : ℂ) :
    ‖A+z • Matrix.diagonal w‖^2=‖A+z • pathAngleProjectedMatrix u w‖^2+
      ‖z‖^2*(∑ j, (u j/pathProfileWindow u j)*‖w j‖^2) := by
  let B := A+z • pathAngleProjectedMatrix u w
  have hB (i j : Fin n) (h : ¬OpenAdjacent i j) : B i j=0 := by
    simp [B,hSupp i j h,pathAngleProjectedMatrix_supported _ _ _ _ h]
  have hBL : (fun i ↦ (Real.sqrt (u i):ℂ)) ᵥ*B=0 := by
    simp [B,Matrix.vecMul_add,Matrix.vecMul_smul,hL,vecMul_pathAngleProjectedMatrix u hu]
  have hEq : B+z • pathAngleNormalMatrix u w=A+z • Matrix.diagonal w := by
    simp only [B,pathAngleProjectedMatrix,smul_sub]
    abel
  rw [← hEq,sq_norm_add_smul_pathAngleNormalMatrix u w B hB hBL,
    sq_norm_pathAngleNormalMatrix u hu]

theorem norm_pathAngleProjectedMatrix_le (u : Fin n → ℝ) (hu : ∀ i, 0<u i) (w : Fin n → ℂ) :
    ‖pathAngleProjectedMatrix u w‖≤Real.sqrt (∑ j, ‖w j‖^2) := by
  have h := sq_norm_add_smul_pathAngleDiagonal u hu w 0 (fun _ _ _ ↦ rfl)
    (Matrix.vecMul_zero _) 1
  simp only [one_smul,zero_add,norm_one,one_pow,one_mul] at h
  have hDiag : ‖(Matrix.diagonal w : Matrix (Fin n) (Fin n) ℂ)‖^2=∑ j, ‖w j‖^2 := by
    simp only [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass,Matrix.diagonal_apply,
      apply_ite (fun z : ℂ ↦ ‖z‖^2),norm_zero,zero_pow (by decide : 2≠0),
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [hDiag] at h
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)),h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ ↦
    mul_nonneg (div_nonneg (hu j).le (pathProfileWindow_pos hu j).le) (sq_nonneg _)))

theorem pathPhaseGaussianEnergy_cancel_leftRatio (u t : Fin n → ℝ) (hu : ∀ i, 0<u i)
    (w : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hSupp : ∀ i j, ¬OpenAdjacent i j → A i j=0)
    (hL : (fun i ↦ (Real.sqrt (u i):ℂ)) ᵥ*A=0) (z : ℂ) :
    ‖A+z • Matrix.diagonal w‖^2+‖z‖^2*
      (∑ j, (1-‖w j‖^2)*(u j/pathProfileWindow u j+t j/pathProfileWindow t j)) =
      ‖A+z • pathAngleProjectedMatrix u w‖^2-‖z‖^2*
        (∑ j, (t j/pathProfileWindow t j)*‖w j‖^2)+
        ‖z‖^2*(∑ j, (u j/pathProfileWindow u j+t j/pathProfileWindow t j)) := by
  rw [sq_norm_add_smul_pathAngleDiagonal u hu w A hSupp hL]
  have hSum : (∑ j, (1-‖w j‖^2)*(u j/pathProfileWindow u j+t j/pathProfileWindow t j)) =
      (∑ j, (u j/pathProfileWindow u j+t j/pathProfileWindow t j))-
        (∑ j, (u j/pathProfileWindow u j)*‖w j‖^2)-
        (∑ j, (t j/pathProfileWindow t j)*‖w j‖^2) := by
    have hTerm (j : Fin n) :
        (1-‖w j‖^2)*(u j/pathProfileWindow u j+t j/pathProfileWindow t j)=
          (u j/pathProfileWindow u j+t j/pathProfileWindow t j)-
          (u j/pathProfileWindow u j)*‖w j‖^2-(t j/pathProfileWindow t j)*‖w j‖^2 := by ring
    simp_rw [hTerm,Finset.sum_sub_distrib]
  rw [hSum]
  ring

end NHBandPoisson
