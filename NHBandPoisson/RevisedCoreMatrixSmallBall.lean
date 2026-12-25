module

public import NHBandPoisson.RevisedCoreSmallBall

/-! The scalar comparison controls all Hilbert–Schmidt tests at once.
A small image forces at least half of the row energy to come from rows
whose individual scalar tests are small. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace NHBandPoisson

variable {m W N : ℕ} {I : Type*} [Fintype I]
local notation "V" => (Fin m → ℂ)

def revisedCoreSmallImage (N : ℕ) (A : Matrix I (Fin m) ℂ) : Set V :=
  {v | (2*m:ℝ) * directionTotal (A *ᵥ v) <
    revisedCoreLevelSize N ^ 2 * matrixSquareMass A * directionTotal v}

theorem measurable_revisedCoreSmallImage (N : ℕ) (A : Matrix I (Fin m) ℂ) :
    MeasurableSet (revisedCoreSmallImage N A) := by
  unfold revisedCoreSmallImage directionTotal
  apply measurableSet_lt <;> fun_prop

theorem revisedCore_mass_rows (A : Matrix I (Fin m) ℂ) :
    matrixSquareMass A = ∑ i, directionTotal (A i) := Finset.sum_comm

theorem revisedCore_smallimage_rows (N : ℕ) (A : Matrix I (Fin m) ℂ)
    (v : V) (hv : v ∈ revisedCoreSmallImage N A) :
    ENNReal.ofReal (matrixSquareMass A) ≤ 2 *
      ∑ i, (revisedCoreSmallForm N (A i)).indicator
        (fun _ ↦ ENNReal.ofReal (directionTotal (A i))) v := by
  classical
  let w (i : I) := directionTotal (A i)
  let s (i : I) := if v ∈ revisedCoreSmallForm N (A i) then w i else 0
  let c := revisedCoreLevelSize N ^ 2 * directionTotal v
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h (i : I) : c * w i ≤ m * ‖(A *ᵥ v) i‖^2 + c*s i := by
    by_cases hi : v ∈ revisedCoreSmallForm N (A i)
    · rw [show s i = w i from ite_eq_left hi]
      exact le_add_of_nonneg_left (by positivity)
    · rw [show s i = 0 from ite_eq_right hi,mul_zero,add_zero]
      change ¬(m:ℝ) * ‖(A *ᵥ v) i‖^2 < revisedCoreLevelSize N ^ 2 * w i * directionTotal v at hi
      unfold c
      rw [mul_right_comm]
      exact le_of_not_gt hi
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ h i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at hs
  rw [show ∑ i, w i = matrixSquareMass A from (revisedCore_mass_rows A).symm] at hs
  change c * matrixSquareMass A ≤ m * directionTotal (A *ᵥ v) + c * ∑ i, s i at hs
  have hh : matrixSquareMass A ≤ 2 * ∑ i, s i := by
    by_contra! hx
    have h₀ : 0 ≤ c*(matrixSquareMass A-2*∑ i,s i) := mul_nonneg hc (sub_nonneg.mpr hx.le)
    change (2*m:ℝ) * directionTotal (A *ᵥ v) <
      revisedCoreLevelSize N ^ 2 * matrixSquareMass A * directionTotal v at hv
    unfold c at hs h₀
    linarith
  have he (i : I) : (revisedCoreSmallForm N (A i)).indicator
      (fun _ ↦ ENNReal.ofReal (directionTotal (A i))) v = ENNReal.ofReal (s i) := by
    by_cases hi : v ∈ revisedCoreSmallForm N (A i)
    · rw [indicator_of_mem hi,show s i = w i from ite_eq_left hi]
    · rw [indicator_of_notMem hi,show s i = 0 from ite_eq_right hi,ENNReal.ofReal_zero]
  have hn (i : I) : 0 ≤ s i := by
    unfold s w directionTotal
    split
    · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · exact le_rfl
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hn i),
    ← show ENNReal.ofReal (2:ℝ) = 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hh

set_option maxHeartbeats 640000 in
theorem revisedCore_matrix_smallball (hm : 4 ≤ m) (hW : W ≤ 2*m) (hN : 0 < N)
    (b : Fin m → ℝ) (hb : ∀ i, b i ∈ Icc (0:ℝ) 3) (d : V) (A : Matrix I (Fin m) ℂ) :
    (N:ℝ≥0∞) * (∫⁻ v in revisedCoreSmallImage N A, revisedCoreWeight W b d v) ≤
      ENNReal.ofReal (16*revisedCoreMoveCost) * ∫⁻ v, revisedCoreWeight W b d v := by
  by_cases ha : 0 < matrixSquareMass A
  swap
  · have he : revisedCoreSmallImage N A = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro v
      exact not_lt.mpr ((mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt ha))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ directionTotal v)).trans
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    simp [he]
  let M := ENNReal.ofReal (matrixSquareMass A)
  let w (i : I) := ENNReal.ofReal (directionTotal (A i))
  let S (i : I) := revisedCoreSmallForm N (A i)
  let f := revisedCoreWeight W b d
  have mf := measurable_revisedCoreWeight W b d
  have mS (i : I) : MeasurableSet (S i) := measurable_revisedCoreSmallForm _ _
  have h (v : V) : M * (revisedCoreSmallImage N A).indicator f v ≤
      2 * ∑ i, w i * (S i).indicator f v := by
    by_cases hv : v ∈ revisedCoreSmallImage N A
    · rw [indicator_of_mem hv]
      refine (mul_le_mul_of_nonneg_right (revisedCore_smallimage_rows N A v hv) zero_le).trans_eq ?_
      rw [mul_assoc,Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : v ∈ S i
        · exact by rw [indicator_of_mem hi,indicator_of_mem hi]
        · exact by rw [indicator_of_notMem hi,indicator_of_notMem hi,zero_mul,mul_zero]
    · rw [indicator_of_notMem hv,mul_zero]
      exact zero_le
  have he := lintegral_mono h (μ:=volume)
  rw [lintegral_const_mul' _ _ (show M ≠ ∞ from ENNReal.ofReal_ne_top),
    lintegral_indicator (measurable_revisedCoreSmallImage N A),
    lintegral_const_mul' _ _ (by simp),lintegral_finsetSum _
      (fun i _ ↦ show Measurable (fun v ↦ w i * (S i).indicator f v) from
        measurable_const.mul (mf.indicator (mS i)))] at he
  have hs (i : I) : (N:ℝ≥0∞) * (∫⁻ v, w i * (S i).indicator f v) ≤
      w i * (ENNReal.ofReal (8*revisedCoreMoveCost) * ∫⁻ v, f v) := by
    rw [lintegral_const_mul' _ _ (show w i ≠ ∞ from ENNReal.ofReal_ne_top),lintegral_indicator (mS i),
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left (revisedCore_scalar_smallball hm hW hN b hb (A i) d) zero_le
  have hw : ∑ i, w i = M := by
    unfold w M
    rw [revisedCore_mass_rows,ENNReal.ofReal_sum_of_nonneg
      (fun i _ ↦ show 0 ≤ directionTotal (A i) from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ (N:ℝ≥0∞) from zero_le)
  rw [mul_left_comm,mul_left_comm (N:ℝ≥0∞) 2,Finset.mul_sum] at hh
  apply (ENNReal.mul_le_mul_iff_right (show M ≠ 0 from (ENNReal.ofReal_pos.mpr ha).ne')
    (show M ≠ ∞ from ENNReal.ofReal_ne_top)).mp
  refine hh.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hs i) zero_le).trans_eq ?_)
  rw [← Finset.sum_mul,hw,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16)]
  norm_num
  unfold f
  ring

end NHBandPoisson
