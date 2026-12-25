module

public import NHBandPoisson.RevisedRingRestricted
public import NHBandPoisson.RingIncidence

/-! Completing the cyclic incidence matrix by the first edge gives
a triangular change of coordinates. The deleted row keeps exactly the
site coordinates used by the original aligned Jacobian calculation. -/

@[expose] public noncomputable section

open Matrix Finset
open NHBandPoisson.RevisedOpen

namespace NHBandPoisson.RevisedRing

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def completeCycle (R : Type*) [CommRing R] (n : ℕ) : Square R (n+1) :=
  Matrix.of (Fin.cons (Pi.single 0 1) (fun i j ↦ cycleIncidenceMatrix R n j i))

theorem completeCycle_sq : (completeCycle R n).det ^ 2 = 1 := by
  have he (i : Fin n) (j : Fin (n+1)) :
      finRotate (n+1) j = i.succ ↔ j = i.castSucc := by
    rw [← (show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt)]
    exact (finRotate (n+1)).injective.eq_iff
  have hT : (completeCycle R n).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    cases i using Fin.cases with
    | zero => simp [completeCycle,hij.ne']
    | succ i =>
      have hne : j ≠ i.castSucc := (lt_trans i.castSucc_lt_succ hij).ne'
      simp [completeCycle,cycleIncidenceMatrix,-finRotate_apply,he,hne,hij.ne']
  rw [Matrix.det_of_isLowerTriangular _ hT, ← prod_pow]
  refine prod_eq_one fun i _ ↦ ?_
  cases i using Fin.cases with
  | zero => simp [completeCycle]
  | succ i =>
    have hne : i.succ ≠ i.castSucc := i.castSucc_lt_succ.ne'
    simp [completeCycle,cycleIncidenceMatrix,-finRotate_apply,he,hne]

def siteChange (R : Type*) [CommRing R] (n : ℕ) : Square R (n+2) :=
  border (completeCycle R n) 1 0 0

theorem siteChange_mul :
    siteChange R n *ᵥ sumDirection (n+1) = Pi.single (0 : Fin (n+1)).succ 1 := by
  funext i
  cases i using Fin.cases with
  | zero => simp [siteChange,border, Matrix.mulVec,dotProduct,Fin.sum_univ_succ,sumDirection]
  | succ i =>
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero => simp [siteChange,border,completeCycle,sumDirection]
    | succ i =>
      have he : ∑ j, (cycleIncidenceMatrix R n) j i = 0 := by
        simp only [cycleIncidenceMatrix,Matrix.of_apply,sum_sub_distrib]
        rw [Equiv.sum_comp (finRotate (n+1)) (fun j ↦ if j=i.succ then (1:R) else 0)]
        simp
      have hne : i.succ.succ ≠ (0 : Fin (n+1)).succ := by simp only [ne_eq,Fin.succ_inj,Fin.succ_ne_zero,not_false_eq_true]
      rw [Pi.single_eq_of_ne hne]
      simp [siteChange,border,completeCycle,sumDirection,he]

def pullSites (M : Square R (n+2)) : Square R (n+1) :=
  let j := (0 : Fin (n+1)).succ.succAbove
  (siteChange R n * M * (siteChange R n)ᵀ).submatrix j j

theorem pullSites_det (M : Square R (n+2)) :
    (pullSites M).det = (rankPencil M (sumDirection (n+1))).det.coeff 1 :=
  det_constraint_change _ (by rw [siteChange,border_mark,one_mul,completeCycle_sq])
    siteChange_mul M

theorem map_siteChange (f : R →+* S) (n : ℕ) :
    f.mapMatrix (siteChange R n) = siteChange S n := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only
    [siteChange,border,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,RingHom.mapMatrix_apply,
      Matrix.map_apply,Pi.zero_apply,map_zero,map_one]
  rename_i i j
  cases i using Fin.cases <;>
    simp [completeCycle,cycleIncidenceMatrix,Pi.single_apply,apply_ite f]

theorem map_pullSites (f : R →+* S) (M : Square R (n+2)) :
    f.mapMatrix (pullSites M) = pullSites (f.mapMatrix M) := by
  let j := (0 : Fin (n+1)).succ.succAbove
  have ht : f.mapMatrix (siteChange R n)ᵀ = (siteChange S n)ᵀ := by rw [← map_siteChange f]; rfl
  change (f.mapMatrix (siteChange R n * M * (siteChange R n)ᵀ)).submatrix j j = _
  rw [map_mul,map_mul,ht,map_siteChange]
  rfl

theorem linearPencil_pullSites {B : Type*} [Fintype B] (A : B → Square R (n+2)) :
    linearPencil (pullSites ∘ A) = pullSites (linearPencil A) := by
  rw [linearPencil_sum,linearPencil_sum]
  simp_rw [Function.comp_apply,map_pullSites]
  ext a b : 1
  simp only [pullSites, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply]

theorem pullSites_border (K : Square R (n+1)) (p : R) (u v : Fin (n+1) → R) :
    pullSites (border K p u v) =
      border ((cycleIncidenceMatrix R n)ᵀ * K * cycleIncidenceMatrix R n) p
        ((cycleIncidenceMatrix R n)ᵀ *ᵥ u) ((cycleIncidenceMatrix R n)ᵀ *ᵥ v) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [pullSites, Matrix.submatrix_apply, Fin.succ_succAbove_zero,
      Fin.succ_succAbove_succ, Fin.zero_succAbove,Matrix.mul_apply,Fin.sum_univ_succ,
      Matrix.transpose_apply,siteChange,border,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,
      completeCycle,Pi.zero_apply,one_mul,mul_one,mul_zero,zero_mul,sum_const_zero,add_zero,
      zero_add, Matrix.mulVec,dotProduct]
  all_goals try simp [mul_comm]

end NHBandPoisson.RevisedRing
