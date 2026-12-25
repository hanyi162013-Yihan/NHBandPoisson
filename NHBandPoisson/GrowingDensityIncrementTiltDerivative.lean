module

public import NHBandPoisson.GrowingDensityPinnedPrefactorDerivative

/-! The inverse neighborhood ratio has uniformly bounded coordinate
derivative throughout the log-increment space. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem abs_growingDensityIncrementTilt_sub_le {n : ℕ} (r : Fin (n+1))
    {q : ℝ} (hq : 0 ≤ q) (x y : Fin n → ℝ) :
    |growingDensityIncrementTilt r q x-growingDensityIncrementTilt r q y| ≤
      (3*q)*∑ i, |x i-y i| := by
  have hBound (a b : Fin n → ℝ) : growingDensityIncrementTilt r q a-
      growingDensityIncrementTilt r q b ≤ (3*q)*∑ i, |a i-b i| := by
    let d := ∑ i, |a i-b i|
    let Da := openPathVertexRatio a r
    let Db := openPathVertexRatio b r
    let ta := growingDensityIncrementTilt r q a
    let tb := growingDensityIncrementTilt r q b
    have hd : 0 ≤ d := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hDa : 0 < Da := openPathVertexRatio_pos _ _
    have hDb : 0 < Db := openPathVertexRatio_pos _ _
    have hq3 : 0 ≤ 3*q := mul_nonneg (by norm_num) hq
    have hb : Db ≤ Real.exp d*Da := by
      simpa only [Da,Db,d,abs_sub_comm (b _)] using openPathVertexRatio_le b a r
    have hInv : Real.exp (-d)*Db ≤ Da := by
      refine (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)).trans_eq ?_
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hT : Real.exp (-d)*ta ≤ tb := by
      change Real.exp (-d)*(3*q/Da) ≤ 3*q/Db
      calc
        _ = (3*q)*(Real.exp (-d)/Da) := by ring
        _ ≤ (3*q)*(1/Db) := mul_le_mul_of_nonneg_left
          ((div_le_div_iff₀ hDa hDb).mpr (by simpa only [one_mul] using hInv)) hq3
        _ = _ := by ring
    have hExp : Real.exp (-d) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr hd)
    have hB : ta ≤ 3*q := (growingDensityIncrementTilt_mem_Icc r hq a).2
    change ta-tb ≤ (3*q)*d
    calc
      _ ≤ ta*(1-Real.exp (-d)) := by linarith only [hT]
      _ ≤ (3*q)*(1-Real.exp (-d)) := mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hExp)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-d)]) hq3
  apply abs_le.mpr
  have hYX := hBound y x
  simp_rw [abs_sub_comm (y _)] at hYX
  exact ⟨by linarith only [hYX], hBound x y⟩

theorem differentiableAt_growingDensityIncrementTilt_coordinate {n : ℕ} (r : Fin (n+1))
    (q : ℝ) (y : Fin n → ℝ) (j : Fin n) (s : ℝ) :
    DifferentiableAt ℝ (fun t ↦ growingDensityIncrementTilt r q (openPathCoordinateShift y j t)) s := by
  unfold growingDensityIncrementTilt
  exact (differentiableAt_const (3*q)).div
    (differentiableAt_openPathVertexRatio_coordinate y j r s) (openPathVertexRatio_pos _ _).ne'

theorem abs_deriv_growingDensityIncrementTilt_coordinate_le {n : ℕ} (r : Fin (n+1))
    {q : ℝ} (hq : 0 ≤ q) (y : Fin n → ℝ) (j : Fin n) :
    |deriv (fun t ↦ growingDensityIncrementTilt r q (openPathCoordinateShift y j t)) 0| ≤ 3*q := by
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (show 0 ≤ 3*q by positivity)
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,openPathCoordinateShift_zero]
  have h := abs_growingDensityIncrementTilt_sub_le r hq (openPathCoordinateShift y j s) y
  have he (i : Fin n) : |openPathCoordinateShift y j s i-y i| = if i=j then |s| else 0 := by
    by_cases hi : i=j
    · subst i
      simp [openPathCoordinateShift_at]
    · rw [openPathCoordinateShift_off y s hi, sub_self, abs_zero, ite_eq_right hi]
  simp_rw [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact h

end NHBandPoisson
