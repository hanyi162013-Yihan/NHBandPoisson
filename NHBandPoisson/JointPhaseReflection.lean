module

public import NHBandPoisson.JointPhaseMeanDirections

/-! Reversing the second input and output direction in the same block
changes the signs of the two radial terms and preserves the other means. -/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

def pathPhaseSpecialSign (j : Fin (n+1)) (p : PathPhaseSite W n) : ℂ :=
  if p=(j,1) then -1 else 1

def pathPhaseReflect (j : Fin (n+1)) (A : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) :
    Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ :=
  Matrix.diagonal (pathPhaseSpecialSign j)*A*Matrix.diagonal (pathPhaseSpecialSign j)

theorem pathPhaseReflect_apply (j : Fin (n+1)) (A : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ)
    (p q : PathPhaseSite W n) :
    pathPhaseReflect j A p q=pathPhaseSpecialSign j p*A p q*pathPhaseSpecialSign j q := by
  simp [pathPhaseReflect]

theorem pathPhaseSpecialSign_sq (j : Fin (n+1)) (p : PathPhaseSite W n) :
    pathPhaseSpecialSign j p^2=1 := by
  unfold pathPhaseSpecialSign
  split <;> norm_num

theorem pathPhaseReflect_involutive (j : Fin (n+1)) :
    Function.Involutive (pathPhaseReflect (W := W) j) := by
  intro A
  ext p q
  rw [pathPhaseReflect_apply,pathPhaseReflect_apply,show
    pathPhaseSpecialSign j p*(pathPhaseSpecialSign j p*A p q*pathPhaseSpecialSign j q)*pathPhaseSpecialSign j q=
      pathPhaseSpecialSign j p^2*A p q*pathPhaseSpecialSign j q^2 by ring,
    pathPhaseSpecialSign_sq,pathPhaseSpecialSign_sq,one_mul,mul_one]

theorem pathPhaseSpecialSign_amplitude (j : Fin (n+1)) (p : PathPhaseSite W n) (hp : p.2=0) :
    pathPhaseSpecialSign j p=1 := by
  unfold pathPhaseSpecialSign
  refine ite_eq_right ?_
  intro he
  have h' : p.2=1 := congrArg Prod.snd he
  have hne : (0 : Fin (W+2))≠1 := by
    intro hz
    have hv := congrArg Fin.val hz
    simp at hv
  exact hne (hp.symm.trans h')

theorem pathPhaseSpecialSign_lift (j : Fin (n+1)) (u : Fin (n+1) → ℂ) (p : PathPhaseSite W n) :
    pathPhaseSpecialSign j p*pathPhaseLiftVector W u p=pathPhaseLiftVector W u p := by
  by_cases hp : p.2=0
  · rw [pathPhaseSpecialSign_amplitude j p hp,one_mul]
  · simp [pathPhaseLiftVector,hp]

theorem pathPhaseSpecialSign_special (j k : Fin (n+1)) (p : PathPhaseSite W n) :
    pathPhaseSpecialSign j p*pathPhaseSpecialVector W k p=
      (if j=k then (-1:ℂ) else 1)*pathPhaseSpecialVector W k p := by
  by_cases hp : p=((k,1) : PathPhaseSite W n)
  · subst p
    simp [pathPhaseSpecialSign,pathPhaseSpecialVector,eq_comm]
  · simp [pathPhaseSpecialVector,hp]

theorem pathPhaseReflect_add (j : Fin (n+1)) (A B : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) :
    pathPhaseReflect j (A+B)=pathPhaseReflect j A+pathPhaseReflect j B := by
  simp only [pathPhaseReflect,Matrix.mul_add,Matrix.add_mul]

theorem pathPhaseReflect_smul (j : Fin (n+1)) (c : ℂ) (A : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) :
    pathPhaseReflect j (c • A)=c • pathPhaseReflect j A := by
  simp only [pathPhaseReflect,Matrix.mul_smul,Matrix.smul_mul]

theorem pathPhaseReflect_vertexColumn (u : Fin (n+1) → ℝ) (j k : Fin (n+1)) :
    pathPhaseReflect j (pathPhaseVertexColumn W u k)=
      (if j=k then (-1:ℂ) else 1) • pathPhaseVertexColumn W u k := by
  ext p q
  simp only [pathPhaseReflect_apply,pathPhaseVertexColumn,Matrix.vecMulVec_apply,Matrix.smul_apply,
    smul_eq_mul,pathPhaseProjectedCornerVector]
  rw [show pathPhaseSpecialSign j p*(pathPhaseLiftVector W _ p*pathPhaseSpecialVector W k q)*pathPhaseSpecialSign j q=
      (pathPhaseSpecialSign j p*pathPhaseLiftVector W _ p)*
        (pathPhaseSpecialSign j q*pathPhaseSpecialVector W k q) by ring]
  rw [pathPhaseSpecialSign_lift,pathPhaseSpecialSign_special]
  ring

theorem pathPhaseReflect_vertexRow (t : Fin (n+1) → ℝ) (j k : Fin (n+1)) :
    pathPhaseReflect j (pathPhaseVertexRow W t k)=
      (if j=k then (-1:ℂ) else 1) • pathPhaseVertexRow W t k := by
  ext p q
  simp only [pathPhaseReflect_apply,pathPhaseVertexRow,Matrix.vecMulVec_apply,Matrix.smul_apply,
    smul_eq_mul,pathPhaseProjectedCornerVector]
  rw [show pathPhaseSpecialSign j p*(pathPhaseSpecialVector W k p*pathPhaseLiftVector W _ q)*pathPhaseSpecialSign j q=
      (pathPhaseSpecialSign j p*pathPhaseSpecialVector W k p)*
        (pathPhaseSpecialSign j q*pathPhaseLiftVector W _ q) by ring]
  rw [pathPhaseSpecialSign_lift,pathPhaseSpecialSign_special]
  ring

theorem pathPhaseReflect_vertexDiagonal (j k : Fin (n+1)) :
    pathPhaseReflect j (pathPhaseVertexDiagonal W k)=pathPhaseVertexDiagonal W k := by
  ext p q
  simp only [pathPhaseReflect_apply,pathPhaseVertexDiagonal,Matrix.vecMulVec_apply]
  rw [show pathPhaseSpecialSign j p*(pathPhaseSpecialVector W k p*pathPhaseSpecialVector W k q)*pathPhaseSpecialSign j q=
      (pathPhaseSpecialSign j p*pathPhaseSpecialVector W k p)*
        (pathPhaseSpecialSign j q*pathPhaseSpecialVector W k q) by ring,
    pathPhaseSpecialSign_special,pathPhaseSpecialSign_special]
  split_ifs <;> simp

theorem pathPhaseReflect_vertexMean (u t : Fin (n+1) → ℝ) (j k : Fin (n+1)) (w : ℂ) (r : ℝ) :
    pathPhaseReflect j (pathPhaseVertexMean W u t k w r)=
      pathPhaseVertexMean W u t k w (if j=k then -r else r) := by
  have hSub (A B : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) :
      pathPhaseReflect j (A-B)=pathPhaseReflect j A-pathPhaseReflect j B := by
    simp only [pathPhaseReflect,Matrix.mul_sub,Matrix.sub_mul]
  unfold pathPhaseVertexMean
  simp only [hSub,pathPhaseReflect_add,pathPhaseReflect_smul,pathPhaseReflect_vertexColumn,
    pathPhaseReflect_vertexRow,pathPhaseReflect_vertexDiagonal,smul_smul]
  split_ifs <;> simp

theorem norm_det_pathPhaseReflect (j : Fin (n+1)) (A : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) :
    ‖(pathPhaseReflect j A).det‖=‖A.det‖ := by
  have h (p : PathPhaseSite W n) : ‖pathPhaseSpecialSign j p‖=1 := by
    unfold pathPhaseSpecialSign
    split <;> simp
  simp only [pathPhaseReflect,Matrix.det_mul,Matrix.det_diagonal,norm_mul,norm_prod,h,Finset.prod_const_one,
    one_mul,mul_one]

theorem pathPhaseReflect_liftMatrix (j : Fin (n+1)) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    pathPhaseReflect j (pathPhaseLiftMatrix W A)=pathPhaseLiftMatrix W A := by
  ext p q
  rw [pathPhaseReflect_apply]
  by_cases hp : p.2=0 <;> by_cases hq : q.2=0 <;>
    simp [pathPhaseLiftMatrix,hp,hq,pathPhaseSpecialSign_amplitude j _]

theorem pathPhaseReflect_diagonal (j : Fin (n+1)) (d : PathPhaseSite W n → ℂ) :
    pathPhaseReflect j (Matrix.diagonal d)=Matrix.diagonal d := by
  ext p q
  by_cases hpq : p=q
  · subst q
    rw [pathPhaseReflect_apply,Matrix.diagonal_apply_eq,show
      pathPhaseSpecialSign j p*d p*pathPhaseSpecialSign j p=pathPhaseSpecialSign j p^2*d p by ring,
      pathPhaseSpecialSign_sq,one_mul]
  · rw [pathPhaseReflect_apply,Matrix.diagonal_apply_ne _ hpq,mul_zero,zero_mul]

theorem pathPhaseReflect_sum {ι : Type*} (j : Fin (n+1)) (s : Finset ι)
    (A : ι → Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) :
    pathPhaseReflect j (∑ i∈s, A i)=∑ i∈s, pathPhaseReflect j (A i) := by
  simp only [pathPhaseReflect,Matrix.mul_sum,Matrix.sum_mul]

theorem pathPhaseReflect_otherVertexMeans (u t : Fin (n+1) → ℝ) (j : Fin (n+1))
    (w : Fin (n+1) → ℂ) :
    pathPhaseReflect j (pathPhaseFixedMean W n+
      ∑ k∈Finset.univ.erase j, pathPhaseVertexMean W u t k (w k) (Real.sqrt (1-‖w k‖^2)))=
    pathPhaseFixedMean W n+
      ∑ k∈Finset.univ.erase j, pathPhaseVertexMean W u t k (w k) (Real.sqrt (1-‖w k‖^2)) := by
  rw [pathPhaseReflect_add,pathPhaseFixedMean,pathPhaseReflect_diagonal,pathPhaseReflect_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [pathPhaseReflect_vertexMean,ite_eq_right (Finset.mem_erase.mp hk).1.symm]

end NHBandPoisson
