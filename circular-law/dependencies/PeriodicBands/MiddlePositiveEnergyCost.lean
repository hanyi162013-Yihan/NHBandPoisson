module

public import PeriodicBands.MiddlePolarNumeratorBudget

/-! # Collecting the middle-square comparison into a positive energy budget -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def middleEnergyCoefficient (R : ℝ) : ℝ := 2 + R ^ 2 + 2 * Real.log 2
def middleComparisonCoefficient (K R : ℝ) : ℝ :=
  middleEnergyCoefficient R + K * (1 + middleEnergyCoefficient R)

theorem middleComparisonCoefficient_pos {K : ℝ} (hK : 0 ≤ K) (R : ℝ) : 0 < middleComparisonCoefficient K R := by
  have hLog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  unfold middleComparisonCoefficient middleEnergyCoefficient
  positivity

theorem middle_positive_cost_collection {K q w r hv hw eB eC eZ eOff zSq R g n : ℝ}
    (hK : 0 ≤ K) (hq : 1 ≤ q) (hw0 : 0 ≤ w) (hrw : r ≤ w)
    (hv0 : 0 ≤ hv) (hhw0 : 0 ≤ hw) (hB0 : 0 ≤ eB) (hC0 : 0 ≤ eC) (hZ0 : 0 ≤ eZ)
    (hOff : eOff ≤ eZ) (hz : zSq ≤ R ^ 2)
    (hG : g ≤ hv + hw + eB / 2 + eC / 2 + r + w * zSq / 2 + 2 * r * Real.log 2)
    (hN : n ≤ hv + hw + eB / 2 + r / 2 + eC / 2 + eZ + w * zSq + 2 * w * Real.log 2) :
    n + K * q * (w + g + eOff) ≤
      middleComparisonCoefficient K R * q * (w + hv + hw + eB + eC + eZ) := by
  let T := w + hv + hw + eB + eC + eZ
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hwT : w ≤ T := by dsimp only [T]; linarith
  have hLog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hrLog := mul_le_mul_of_nonneg_right hrw hLog
  have hzW := mul_le_mul_of_nonneg_left hz hw0
  have hScale := mul_le_mul_of_nonneg_left hwT (show 0 ≤ R ^ 2 + 2 * Real.log 2 by positivity)
  have hg : g ≤ middleEnergyCoefficient R * T := by
    unfold middleEnergyCoefficient
    dsimp only [T] at *
    nlinarith [sq_nonneg R]
  have hn : n ≤ middleEnergyCoefficient R * T := by
    unfold middleEnergyCoefficient
    dsimp only [T] at *
    nlinarith
  have hBody : w + g + eOff ≤ (1 + middleEnergyCoefficient R) * T := by
    dsimp only [T] at *
    linarith
  have hBodyCost := mul_le_mul_of_nonneg_left hBody (mul_nonneg hK (by linarith : 0 ≤ q))
  have hDT : 0 ≤ middleEnergyCoefficient R * T := by unfold middleEnergyCoefficient; positivity
  have hScaleN : middleEnergyCoefficient R * T ≤ q * (middleEnergyCoefficient R * T) := by nlinarith
  unfold middleComparisonCoefficient
  nlinarith only [hn, hBodyCost, hScaleN]

def middlePositiveEnergy {w r : ℕ} (B C Z : Matrix (Fin w) (Fin w) ℂ)
    (Q S : Matrix (Fin w) (Fin r) ℂ) : ℝ :=
  (w : ℝ) + lowerFrameHeight Q + lowerFrameHeight S + matrixFrobeniusSq B + matrixFrobeniusSq C + matrixFrobeniusSq Z

theorem fresh_middle_log_ratio_positive_energy_bound {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q R S : Matrix (Fin w) (Fin r) ℂ)
    (hB : IsUnit B) (hC : IsUnit C)
    (hV : P.conjTranspose * P + Q.conjTranspose * Q = 1)
    (hW : R.conjTranspose * R + S.conjTranspose * S = 1)
    (hQ : (Q.conjTranspose * Q).PosDef) (hS : (S.conjTranspose * S).PosDef)
    (I J : Fin r ↪o Fin w) {K radius : ℝ} (hK : 0 ≤ K) (hz : ‖z‖ ≤ radius)
    (q : ℕ) (hq : 0 < q)
    (hCutoff : Real.exp (-K * q * ((w : ℝ) + graphLogVolume (actualMiddlePolarShift B C z P Q R S) +
      matrixFrobeniusSq (offTestedRectangle Z I J))) ≤ ‖(actualMiddlePolarCompression B C Z z P Q R S).det‖) :
    freshMiddleLogRatio B C Z z P Q R S ≤
      middleComparisonCoefficient K radius * q * middlePositiveEnergy B C Z Q S := by
  have hPos : 0 < ‖(actualMiddlePolarCompression B C Z z P Q R S).det‖ := (Real.exp_pos _).trans_le hCutoff
  have hM := norm_ne_zero_iff.mp hPos.ne'
  have hLog := Real.log_le_log (Real.exp_pos _) hCutoff
  rw [Real.log_exp] at hLog
  have hCancel := fresh_middle_log_ratio_polar_cancellation B C Z z P Q R S hB hC hQ hS hM
  have hNumerator := middle_polar_numerator_gram_budget B C Z z R S hB hC hW hS
  have hShift := fresh_middle_actual_polar_shift_budget B C z P Q R S hB hV hW hQ hS
  change graphLogVolume (actualMiddlePolarShift B C z P Q R S) ≤ _ at hShift
  have hBEnergy := graphLogVolume_le_half_energy B
  have hCEnergy := graphLogVolume_le_half_energy C
  change graphLogVolume B ≤ matrixFrobeniusSq B / 2 at hBEnergy
  change graphLogVolume C ≤ matrixFrobeniusSq C / 2 at hCEnergy
  have hG : graphLogVolume (actualMiddlePolarShift B C z P Q R S) ≤
      lowerFrameHeight Q + lowerFrameHeight S + matrixFrobeniusSq B / 2 + matrixFrobeniusSq C / 2 +
        (r : ℝ) + (w : ℝ) * ‖z‖ ^ 2 / 2 + 2 * (r : ℝ) * Real.log 2 := by linarith
  have hN : frameGramLogVolume (middlePolarNumerator B C Z z R S) + lowerFrameHeight Q ≤
      lowerFrameHeight Q + lowerFrameHeight S + matrixFrobeniusSq B / 2 + (r : ℝ) / 2 +
        matrixFrobeniusSq C / 2 + matrixFrobeniusSq Z + (w : ℝ) * ‖z‖ ^ 2 + 2 * (w : ℝ) * Real.log 2 := by linarith
  have hCollected := middle_positive_cost_collection hK (show (1 : ℝ) ≤ q by exact_mod_cast hq)
    (Nat.cast_nonneg w) (show (r : ℝ) ≤ w by exact_mod_cast frame_polar_dimension_le Q hQ)
    (lower_frame_height_nonneg P Q hV hQ) (lower_frame_height_nonneg R S hW hS)
    (show 0 ≤ matrixFrobeniusSq B by unfold matrixFrobeniusSq; positivity)
    (show 0 ≤ matrixFrobeniusSq C by unfold matrixFrobeniusSq; positivity)
    (show 0 ≤ matrixFrobeniusSq Z by unfold matrixFrobeniusSq; positivity)
    (offTestedRectangle_energy_le Z I J) (pow_le_pow_left₀ (norm_nonneg z) hz 2) hG hN
  change _ ≤ middleComparisonCoefficient K radius * (q : ℝ) * middlePositiveEnergy B C Z Q S at hCollected
  rw [hCancel]
  linarith

end PeriodicBands
