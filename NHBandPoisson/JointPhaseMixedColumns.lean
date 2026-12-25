module

public import NHBandPoisson.JointPhaseSplitMatrix
public import NHBandPoisson.OpenGapSupport

/-! Every mixed output-amplitude column is supported on the neighboring
blocks and is orthogonal to the left aligned profile. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem pathPhaseProjectNoise_supported (u t : Fin (n+1) → ℝ) (H : PathPhaseMatrix W n)
    (p q : PathPhaseSite W n) (h : ¬OpenAdjacent p.1 q.1) :
    pathPhaseProjectNoise u t H p q=0 := by
  simp [pathPhaseProjectNoise,h]

theorem pathPhaseProjectNoise_amplitude_zero (u t : Fin (n+1) → ℝ) (H : PathPhaseMatrix W n)
    (i j : Fin (n+1)) :
    pathPhaseProjectNoise u t H (i,0) (j,0)=0 := by
  by_cases h : OpenAdjacent i j <;> simp [pathPhaseProjectNoise,h]

theorem pathPhaseProjectNoise_mixedColumn_constraint (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (H : PathPhaseMatrix W n) (q : PathPhaseSite W n) (hq : q.2≠0) :
    (∑ i, (Real.sqrt (u i):ℂ)*pathPhaseProjectNoise u t H (i,0) q)=0 := by
  let J := Finset.univ.filter (fun i ↦ OpenAdjacent i q.1)
  let C : ℂ := ∑ i∈J, (Real.sqrt (u i):ℂ)*H (i,0) q
  let U : ℂ := pathProfileWindow u q.1
  have hU : U≠0 := Complex.ofReal_ne_zero.mpr (pathProfileWindow_pos hu q.1).ne'
  have hTerm (i : Fin (n+1)) :
      (Real.sqrt (u i):ℂ)*pathPhaseProjectNoise u t H (i,0) q=
        if OpenAdjacent i q.1 then (Real.sqrt (u i):ℂ)*H (i,0) q-(u i:ℂ)/U*C else 0 := by
    by_cases ha : OpenAdjacent i q.1
    · simp only [pathPhaseProjectNoise,Matrix.of_apply,ha,hq,ite_true,ite_false,
        pathPhaseNoiseColumnCorrection,mul_sub]
      have hS : (Real.sqrt (u i):ℂ)*(Real.sqrt (u i):ℂ)=(u i:ℂ) := by
        rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hu i).le]
      change (Real.sqrt (u i):ℂ)*H (i,0) q-(Real.sqrt (u i):ℂ)*((Real.sqrt (u i):ℂ)/U*C)=_
      rw [← mul_assoc,← mul_div_assoc,hS]
    · simp [pathPhaseProjectNoise,ha]
  simp only [hTerm,← Finset.sum_filter,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div]
  change C-(∑ i∈J, (u i:ℂ))/U*C=0
  have hSum : (∑ i∈J, (u i:ℂ))=U := by rw [← Complex.ofReal_sum]; rfl
  rw [hSum,div_self hU,one_mul,sub_self]

theorem pathPhaseTransverseMean_amplitude_zero (u t : Fin (n+1) → ℝ) (w : Fin (n+1) → ℂ) (i j : Fin (n+1)) :
    pathPhaseTransverseMean W u t w (i,0) (j,0)=0 := by
  have h01 : (0 : Fin (W+2))≠1 := by intro he; have := congrArg Fin.val he; simp_all
  have hSp (b k : Fin (n+1)) : pathPhaseSpecialVector W b (k,0)=0 := by
    simp [pathPhaseSpecialVector,h01]
  have hF : pathPhaseFixedMean W n (i,0) (j,0)=0 := by
    by_cases hij : i=j <;> simp [pathPhaseFixedMean,hij]
  simp only [pathPhaseTransverseMean,Matrix.add_apply,hF,Matrix.sum_apply,zero_add]
  apply Finset.sum_eq_zero
  intro b _
  simp [pathPhaseVertexMean,pathPhaseVertexColumn,pathPhaseVertexRow,pathPhaseVertexDiagonal,
    Matrix.vecMulVec_apply,hSp]

theorem pathPhaseTransverseMean_mixedColumn_formula (u t : Fin (n+1) → ℝ) (w : Fin (n+1) → ℂ)
    (i : Fin (n+1)) (q : PathPhaseSite W n) (hq : q.2≠0) :
    pathPhaseTransverseMean W u t w (i,0) q=
      ((Real.sqrt (1-‖w q.1‖^2):ℂ)*pathPhaseSpecialVector W q.1 q)*
        pathAngleProjectedMatrix u (Pi.single q.1 1) i q.1 := by
  have h01 : (0 : Fin (W+2))≠1 := by intro he; have := congrArg Fin.val he; simp_all
  have hSp (b : Fin (n+1)) : pathPhaseSpecialVector W b (i,0)=0 := by
    simp [pathPhaseSpecialVector,h01]
  have hD : (i,0)≠q := fun h ↦ hq (congrArg Prod.snd h).symm
  simp only [pathPhaseTransverseMean,pathPhaseFixedMean,Matrix.add_apply,Matrix.diagonal_apply_ne _ hD,zero_add,
    Matrix.sum_apply,pathPhaseVertexMean,pathPhaseVertexColumn,pathPhaseVertexRow,pathPhaseVertexDiagonal,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,hSp,zero_mul,mul_zero,add_zero,sub_zero,
    pathPhaseProjectedCornerVector,pathPhaseLiftVector,ite_true]
  rw [Finset.sum_eq_single q.1]
  · ring
  · intro b _ hb
    have hq' : q≠(b,1) := fun h ↦ hb (congrArg Prod.fst h).symm
    simp [pathPhaseSpecialVector,hq']
  · simp

theorem pathPhaseTransverseMean_mixedColumn_supported (u t : Fin (n+1) → ℝ) (w : Fin (n+1) → ℂ)
    (i : Fin (n+1)) (q : PathPhaseSite W n) (hq : q.2≠0) (h : ¬OpenAdjacent i q.1) :
    pathPhaseTransverseMean W u t w (i,0) q=0 := by
  rw [pathPhaseTransverseMean_mixedColumn_formula u t w i q hq,
    pathAngleProjectedMatrix_supported _ _ _ _ h,mul_zero]

theorem pathPhaseTransverseMean_mixedColumn_constraint (u t : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i)
    (w : Fin (n+1) → ℂ) (q : PathPhaseSite W n) (hq : q.2≠0) :
    (∑ i, (Real.sqrt (u i):ℂ)*pathPhaseTransverseMean W u t w (i,0) q)=0 := by
  have h := congrFun (vecMul_pathAngleProjectedMatrix u hu (Pi.single q.1 1)) q.1
  change (∑ i, (Real.sqrt (u i):ℂ)*pathAngleProjectedMatrix u (Pi.single q.1 1) i q.1)=0 at h
  simp_rw [pathPhaseTransverseMean_mixedColumn_formula u t w _ q hq,
    mul_left_comm (↑(Real.sqrt (u _))) ((Real.sqrt (1-‖w q.1‖^2):ℂ)*pathPhaseSpecialVector W q.1 q),
    ← Finset.mul_sum,h,mul_zero]

end NHBandPoisson
