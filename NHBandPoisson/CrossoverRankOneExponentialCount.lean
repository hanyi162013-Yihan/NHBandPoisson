module

public import NHBandPoisson.CrossoverLogarithmicSpectrumCount

/-! At a pin, the complementary determinant controls all exponential
moments of the number of roots in a smaller disk. -/

@[expose] public noncomputable section

open Matrix Metric Real MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def crossoverClosedDiskCount (r : ℝ) (A : Matrix I I ℂ) : ℝ :=
  ∑ j, if ‖orderedEigenvalues A j‖≤r then 1 else 0

theorem measurable_crossoverClosedDiskCount (r : ℝ) :
    Measurable (crossoverClosedDiskCount (I:=I) r) := by
  unfold crossoverClosedDiskCount
  apply Finset.measurable_fun_sum
  intro j _
  exact measurable_const.ite
    (measurableSet_le (measurable_orderedEigenvalues.eval (a:=j)).norm measurable_const)
    measurable_const

private theorem orderedEigenvalues_ne_zero_of_det_ne_zero (A : Matrix I I ℂ) (hA : A.det≠0)
    (i : Fin (Fintype.card I)) : orderedEigenvalues A i≠0 := by
  intro hZ
  have h := orderedEigenvalues_isRoot A i
  rw [hZ] at h
  change A.charpoly.eval 0=0 at h
  rw [Matrix.eval_charpoly,map_zero,zero_sub,Matrix.det_neg] at h
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hA) h

set_option maxHeartbeats 1700000 in
theorem crossover_norm_sq_mul_exp_closedDiskCount_le_tiltedCircleAverage (B : Matrix I I ℂ)
    (a ε c : ℂ) (hε : ε≠0) {r s : ℝ} (hr : 0<r) (hs : 0≤s) :
    let R := r*Real.exp (s/2)
    let A := ε⁻¹ • (B-a • 1)
    let D := (B-a • 1).det
    ‖D‖^2*Real.exp (s*crossoverClosedDiskCount r A)≤
      Real.circleAverage (fun z ↦ ‖Complex.exp (c*z)*(B-(a+ε*z) • 1).det‖^2) 0 R := by
  intro R A D
  by_cases hD : D=0
  · rw [hD,norm_zero,zero_pow (by decide : 2≠0),zero_mul]
    exact circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _
  have hA : A.det≠0 := by
    unfold A
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hε)) hD
  have hR : 0<R := mul_pos hr (Real.exp_pos _)
  have hrR : r≤R := le_mul_of_one_le_right hr.le (Real.one_le_exp_iff.mpr (by positivity))
  have hLog : Real.log (R/r)=s/2 := by
    rw [show R/r=Real.exp (s/2) by unfold R; field_simp,Real.log_exp]
  have hLower : s*crossoverClosedDiskCount r A≤crossoverLogarithmicSpectrumCount R A := by
    unfold crossoverClosedDiskCount crossoverLogarithmicSpectrumCount
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let z := orderedEigenvalues A i
    change s*(if ‖z‖≤r then 1 else 0)≤2*logarithmicDiskWeight R z
    by_cases hz : ‖z‖≤r
    · have hPos : 0<‖z‖ := norm_pos_iff.mpr (orderedEigenvalues_ne_zero_of_det_ne_zero A hA i)
      have hComp : R/r≤R/‖z‖ := div_le_div_of_nonneg_left hR.le hPos hz
      have hLog' := Real.log_le_log (div_pos hR hr) hComp
      rw [hLog] at hLog'
      unfold logarithmicDiskWeight
      rw [if_pos hz,if_pos (hz.trans hrR),mul_one,← div_eq_mul_inv]
      linarith only [hLog']
    · rw [if_neg hz,mul_zero]
      exact mul_nonneg (by norm_num) (logarithmicDiskWeight_nonneg _ _)
  have h := exp_crossoverLogarithmicSpectrumCount_le_circleAverage B (a:=a) (ε:=ε)
    c hε hD hR
  have hSq : 0<‖D‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hD)
  have hPoint (z : ℂ) :
      ‖Complex.exp (c*z)*(B-(a+ε*z) • 1).det/D‖^2 =
        (‖D‖^2)⁻¹ • ‖Complex.exp (c*z)*(B-(a+ε*z) • 1).det‖^2 := by
    rw [norm_div,div_pow,smul_eq_mul,div_eq_mul_inv,mul_comm]
  change Real.exp (crossoverLogarithmicSpectrumCount R A)≤
    Real.circleAverage (fun z ↦ ‖Complex.exp (c*z)*(B-(a+ε*z) • 1).det/D‖^2) 0 R at h
  simp_rw [hPoint,Real.circleAverage_fun_smul,smul_eq_mul] at h
  rw [mul_comm ((‖D‖^2)⁻¹),← div_eq_mul_inv] at h
  calc
    _ = Real.exp (s*crossoverClosedDiskCount r A)*‖D‖^2 := mul_comm _ _
    _ ≤ _ := (le_div_iff₀ hSq).mp ((Real.exp_le_exp.mpr hLower).trans h)

set_option maxHeartbeats 1700000 in
theorem crossover_norm_sq_mul_exp_closedDiskCount_le_circleAverage (B : Matrix I I ℂ)
    (a ε : ℂ) (hε : ε≠0) {r s : ℝ} (hr : 0<r) (hs : 0≤s) :
    let R := r*Real.exp (s/2)
    let A := ε⁻¹ • (B-a • 1)
    let D := (B-a • 1).det
    ‖D‖^2*Real.exp (s*crossoverClosedDiskCount r A)≤
      Real.circleAverage (fun z ↦ ‖(B-(a+ε*z) • 1).det‖^2) 0 R := by
  simpa only [zero_mul,Complex.exp_zero,one_mul] using
    crossover_norm_sq_mul_exp_closedDiskCount_le_tiltedCircleAverage B a ε 0 hε hr hs

end NHBandPoisson
