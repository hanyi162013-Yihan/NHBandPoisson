module

public import NHBandPoisson.OpenKernelPathPotential
public import NHBandPoisson.LogProfileJacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The free path-increment coordinates carry ordinary Lebesgue measure. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

def openPathPrefixLog {n : ℕ} (y : Fin n → ℝ) (b : Fin (n+1)) : ℝ :=
  ∑ i, if i.val < b.val then y i else 0

def openPathCumulativeLog {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  openPathPrefixLog y i.succ

def openPathCumulativeMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0

theorem openPathCumulativeLog_eq_mulVec {n : ℕ} (y : Fin n → ℝ) :
    openPathCumulativeLog y = openPathCumulativeMatrix n *ᵥ y := by
  funext i
  unfold openPathCumulativeLog openPathPrefixLog
  change (∑ j, if j.val < i.succ.val then y j else 0) =
    ∑ j, (if j ≤ i then (1 : ℝ) else 0) * y j
  apply Finset.sum_congr rfl
  intro j _
  have h : j.val < i.succ.val ↔ j ≤ i := by
    change j.val < i.val+1 ↔ j.val ≤ i.val
    omega
  simp only [h,ite_mul,one_mul,zero_mul]

@[simp] theorem det_openPathCumulativeMatrix (n : ℕ) : (openPathCumulativeMatrix n).det = 1 := by
  have h : (openPathCumulativeMatrix n).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [openPathCumulativeMatrix,not_le.mpr hij]
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [openPathCumulativeMatrix]

theorem measurePreserving_openPathCumulativeLog (n : ℕ) :
    MeasurePreserving (openPathCumulativeLog (n := n)) := by
  have he : openPathCumulativeLog (n := n) = (openPathCumulativeMatrix n).toLin' :=
    funext (fun y ↦ openPathCumulativeLog_eq_mulVec y)
  rw [he]
  refine ⟨by fun_prop, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by simp), det_openPathCumulativeMatrix]
  simp

theorem pinnedProfileMass_openPathCumulativeLog {n : ℕ} (y : Fin n → ℝ) (b : Fin (n+1)) :
    pinnedProfileMass (openPathCumulativeLog y) b = Real.exp (openPathPrefixLog y b) := by
  refine Fin.cases ?_ (fun i ↦ ?_) b
  · simp [pinnedProfileMass,openPathPrefixLog]
  · rfl

theorem pathLogMassIncrements_pinnedProfileMass {n : ℕ} (y : Fin n → ℝ) :
    pathLogMassIncrements (pinnedProfileMass (openPathCumulativeLog y)) = y := by
  funext j
  rw [pathLogMassIncrements,pinnedProfileMass_openPathCumulativeLog,pinnedProfileMass_openPathCumulativeLog,
    Real.log_exp,Real.log_exp,openPathPrefixLog,openPathPrefixLog,← Finset.sum_sub_distrib]
  have h (i : Fin n) :
      (if i.val < j.succ.val then y i else 0) -
        (if i.val < j.castSucc.val then y i else 0) = if i=j then y j else 0 := by
    rcases lt_trichotomy i j with ht | he | ht
    · have hr : i.val < j.castSucc.val := ht
      have hs : i.val < j.succ.val := by simp [Fin.val_succ]; omega
      rw [ite_eq_left hs,ite_eq_left hr,ite_eq_right (ne_of_lt ht),sub_self]
    · subst i
      simp
    · have hr : ¬ i.val < j.castSucc.val := not_lt.mpr ht.le
      have hs : ¬ i.val < j.succ.val := by
        have hr' : j.val < i.val := ht
        simp [Fin.val_succ]
        omega
      rw [ite_eq_right hs,ite_eq_right hr,ite_eq_right (ne_of_gt ht),sub_self]
  simp_rw [h,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end NHBandPoisson
