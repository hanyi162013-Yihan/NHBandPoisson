module

public import NHBandPoisson.JointPhaseAngleShift
public import NHBandPoisson.JointPhasePhysicalPotential

/-! The two mixed normal components of the rotated spectral shift
produce the profile-ratio energy in Appendix E.2. -/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def pathPhaseAngleRadius (w : Fin (n+1) → ℂ) : Fin (n+1) → ℂ :=
  fun j ↦ (Real.sqrt (1-‖w j‖^2):ℂ)

theorem pathPhaseMixedColumnNormal_angleShift (u : Fin (n+1) → ℝ)
    (w : Fin (n+1) → ℂ) (p q : PathPhaseSite W n) :
    pathPhaseMixedColumnNormal u (pathPhaseAngleShift W w) p q=
      if p.2=0 ∧ q.2=1 then pathAngleNormalMatrix u (pathPhaseAngleRadius w) p.1 q.1 else 0 := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  have h01 : (1:Fin (W+2))≠0 := by intro h; have hv := congrArg Fin.val h; simp at hv
  by_cases ha : a=0
  · subst a
    by_cases hj : OpenAdjacent i j
    · by_cases hb : b=1
      · subst b
        have hCorr := pathPhaseNoiseColumnCorrection_angleShift (W:=W) u w i (j,1) h01 hj
        simp only [pathPhaseMixedColumnNormal,Matrix.of_apply,Prod.snd,Prod.fst,hj,h01,
          true_and,ite_true,and_self,hCorr,pathPhaseSpecialVector,Pi.single_eq_same,mul_one,
          pathAngleNormalMatrix,pathAngleNormalCoefficient,pathPhaseAngleRadius]
        rw [ite_eq_left h01]
        ring
      · by_cases hB : b=0
        · simp [pathPhaseMixedColumnNormal,hB,h01]
        · have hCorr := pathPhaseNoiseColumnCorrection_angleShift (W:=W) u w i (j,b) hB hj
          simp [pathPhaseMixedColumnNormal,hj,hB,hb,hCorr,pathPhaseSpecialVector]
    · simp [pathPhaseMixedColumnNormal,hj,pathAngleNormalMatrix]
  · simp [pathPhaseMixedColumnNormal,ha]

theorem pathPhaseMixedRowNormal_angleShift (t : Fin (n+1) → ℝ)
    (w : Fin (n+1) → ℂ) (p q : PathPhaseSite W n) :
    pathPhaseMixedRowNormal t (pathPhaseAngleShift W w) p q=
      if p.2=1 ∧ q.2=0 then pathAngleNormalMatrix t (pathPhaseAngleRadius w) q.1 p.1 else 0 := by
  unfold pathPhaseMixedRowNormal
  rw [Matrix.transpose_apply,pathPhaseAngleShift_transpose,pathPhaseMixedColumnNormal_angleShift]
  simp [and_comm]

theorem norm_sq_pathPhaseMixedColumnNormal_angleShift (u : Fin (n+1) → ℝ)
    (hu : ∀ j,0<u j) (w : Fin (n+1) → ℂ) (hw : ∀ j,‖w j‖≤1) :
    ‖pathPhaseMixedColumnNormal u (pathPhaseAngleShift W w)‖^2=
      ∑ j, (u j/pathProfileWindow u j)*(1-‖w j‖^2) := by
  let D := pathAngleNormalMatrix u (pathPhaseAngleRadius w)
  have h (p q : PathPhaseSite W n) :
      ‖pathPhaseMixedColumnNormal u (pathPhaseAngleShift W w) p q‖^2=
        if p.2=0 ∧ q.2=1 then ‖D p.1 q.1‖^2 else 0 := by
    rw [pathPhaseMixedColumnNormal_angleShift]
    split <;> simp [D]
  have hNorm : ‖pathPhaseMixedColumnNormal u (pathPhaseAngleShift W w)‖^2=‖D‖^2 := by
    simp only [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass,h]
    have hsum (q : PathPhaseSite W n) :
        (∑ p : PathPhaseSite W n, if p.2=0 ∧ q.2=1 then ‖D p.1 q.1‖^2 else 0)=
          if q.2=1 then ∑ i,‖D i q.1‖^2 else 0 := by
      by_cases hq : q.2=1
      · rw [if_pos hq,Fintype.sum_prod_type]
        simp only [Prod.snd,Prod.fst,hq,and_true,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      · simp [hq]
    simp_rw [hsum]
    rw [Fintype.sum_prod_type]
    simp only [Prod.snd,Prod.fst,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [hNorm,sq_norm_pathAngleNormalMatrix u hu]
  apply Finset.sum_congr rfl
  intro j _
  have hj : 0≤1-‖w j‖^2 := by nlinarith [norm_nonneg (w j),hw j]
  rw [pathPhaseAngleRadius,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hj]

theorem norm_sq_pathPhaseMixedRowNormal_angleShift (t : Fin (n+1) → ℝ)
    (ht : ∀ j,0<t j) (w : Fin (n+1) → ℂ) (hw : ∀ j,‖w j‖≤1) :
    ‖pathPhaseMixedRowNormal t (pathPhaseAngleShift W w)‖^2=
      ∑ j, (t j/pathProfileWindow t j)*(1-‖w j‖^2) := by
  rw [pathPhaseMixedRowNormal,pathPhaseAngleShift_transpose]
  simp only [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simpa only [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass] using
    (norm_sq_pathPhaseMixedColumnNormal_angleShift (W:=W) t ht w hw)

theorem norm_sq_pathPhaseAngleShift_normalParts (u t : Fin (n+1) → ℝ)
    (hu : ∀ j,0<u j) (ht : ∀ j,0<t j) (w : Fin (n+1) → ℂ) (hw : ∀ j,‖w j‖≤1)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (z : ℂ) :
    ‖pathPhaseLiftMatrix W A+z • (pathPhaseMixedColumnNormal u (pathPhaseAngleShift W w)+
      pathPhaseMixedRowNormal t (pathPhaseAngleShift W w))‖^2 =
      ‖A‖^2+‖z‖^2*(∑ j,(1-‖w j‖^2)*(u j/pathProfileWindow u j+t j/pathProfileWindow t j)) := by
  let C := pathPhaseMixedColumnNormal u (pathPhaseAngleShift W w)
  let R := pathPhaseMixedRowNormal t (pathPhaseAngleShift W w)
  let L := pathPhaseLiftMatrix W A
  have hPt (p q : PathPhaseSite W n) :
      ‖(L+z • (C+R)) p q‖^2=‖L p q‖^2+‖z‖^2*‖C p q‖^2+‖z‖^2*‖R p q‖^2 := by
    by_cases ha : OpenAdjacent p.1 q.1 <;> by_cases hp : p.2=0 <;> by_cases hq : q.2=0 <;>
      simp [L,C,R,pathPhaseMixedColumnNormal,pathPhaseMixedRowNormal_apply,pathPhaseLiftMatrix,ha,hp,hq,
        Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  have hL : ‖L‖^2=‖A‖^2 := by
    simp only [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass]
    have hsum (q : PathPhaseSite W n) :
        (∑ p : PathPhaseSite W n, ‖L p q‖^2)=if q.2=0 then ∑ i,‖A i q.1‖^2 else 0 := by
      by_cases hq : q.2=0
      · rw [if_pos hq,Fintype.sum_prod_type]
        simp only [L,pathPhaseLiftMatrix,Matrix.of_apply,Prod.snd,Prod.fst,hq,and_true,
          apply_ite (fun x : ℂ ↦ ‖x‖^2),norm_zero,zero_pow (by decide : 2≠0),
          Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      · simp [L,pathPhaseLiftMatrix,hq]
    simp_rw [hsum]
    rw [Fintype.sum_prod_type]
    simp only [Prod.snd,Prod.fst,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change ‖L+z • (C+R)‖^2=_
  calc
    _=‖L‖^2+‖z‖^2*‖C‖^2+‖z‖^2*‖R‖^2 := by
      simp only [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass,hPt,Finset.sum_add_distrib,
        ← Finset.mul_sum]
    _=_ := by
      unfold C R
      rw [hL,norm_sq_pathPhaseMixedColumnNormal_angleShift u hu w hw,
        norm_sq_pathPhaseMixedRowNormal_angleShift t ht w hw]
      have hsum : (∑ j,(1-‖w j‖^2)*(u j/pathProfileWindow u j+t j/pathProfileWindow t j))=
          (∑ j,(u j/pathProfileWindow u j)*(1-‖w j‖^2))+
          (∑ j,(t j/pathProfileWindow t j)*(1-‖w j‖^2)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hsum]
      ring

end NHBandPoisson
