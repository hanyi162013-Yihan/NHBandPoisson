module

public import NHBandPoisson.PoissonBufferWindow

/-! Absorb the cost of refilling a square-root length interval. The bound
uses only the width and the increment bound. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


def probeBufferLoss (D w : ℝ) :=
  Real.exp ((60+5*D)*(w*Real.log w^2) - ((1/4)/32)*w^((5:ℝ)/4))

private theorem probeBuffer_ratio_log (hW : (2:ℝ) ≤ W) (D : ℝ) (hD : 0≤D)
    (hl : 1≤Real.log W) :
    Real.log (Real.exp (2*D)*(1+3*(W:ℝ)) / probeBufferUnit W D) ≤
      (52+5*D)*Real.log W := by
  let w := (W:ℝ)
  have hw : 0<w := by linarith
  have h1 : Real.log (1+3*w) ≤ 4+Real.log w := by
    refine (Real.log_le_log (by positivity) (show 1+3*w≤4*w by linarith)).trans ?_
    rw [Real.log_mul (by norm_num) hw.ne']
    exact add_le_add (Real.log_le_self (by norm_num)) le_rfl
  have h2 : Real.log (w+1) ≤ 2+Real.log w := by
    refine (Real.log_le_log (by positivity) (show w+1≤2*w by linarith)).trans ?_
    rw [Real.log_mul (by norm_num) hw.ne']
    exact add_le_add (Real.log_le_self (by norm_num)) le_rfl
  have h3 := Real.log_le_self (by norm_num : (0:ℝ)≤3)
  have h4 := mul_le_mul_of_nonneg_left hl hD
  unfold probeBufferUnit probeBufferBase
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_exp,
      Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),Real.log_exp,Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_div (by positivity) (by positivity),Real.log_one,
      Real.log_div (by positivity) (by positivity),Real.log_exp]
  push_cast
  unfold w at *
  linarith only [h1,h2,h3,h4,hl]

theorem probeBuffer_penalty_scale (hW : (2:ℝ) ≤ W) (D : ℝ) (hD : 0≤D)
    (hl : 1≤Real.log W) (hLarge : 32*Real.log 8≤(W:ℝ)^((3:ℝ)/4))
    {m : ℕ} (hLow : (1/4:ℝ)*(W:ℝ)^((1:ℝ)/2) ≤ m) (hHigh : m≤W) :
    probeBufferPenalty W D ((W:ℝ)^(-(1:ℝ)/8)) m ≤ probeBufferLoss D W := by
  let w := (W:ℝ)
  have hw : 0<w := by linarith
  let A := Real.exp (2*D)*(1+3*w)
  let B := probeBufferUnit W D
  have hA : 0<A := by unfold A; positivity
  have hB : 0<B := by unfold B probeBufferUnit probeBufferBase; positivity
  have hRatio : A^m/probeBufferDenom W D m ≤ Real.exp ((60+5*D)*(w*Real.log w^2)) := by
    have hId : A^m/probeBufferDenom W D m =
        Real.exp (8*w + (m:ℝ)*Real.log (A/B)) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (div_pos hA hB)]
      unfold probeBufferDenom
      rw [Real.exp_neg]
      change A^m/((Real.exp (8*w))⁻¹*B^m)=_
      rw [div_pow]
      field_simp
    rw [hId,Real.exp_le_exp]
    have hm : (m:ℝ)≤w := by unfold w; exact_mod_cast hHigh
    have h' : 1≤Real.log w := hl
    have hlog : Real.log (A/B) ≤ (52+5*D)*Real.log w := probeBuffer_ratio_log hW D hD hl
    have hl' : Real.log w ≤ Real.log w^2 := by nlinarith only [h']
    have hC : (m:ℝ)*Real.log (A/B) ≤ w*((52+5*D)*Real.log w^2) :=
      (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)).trans
        (mul_le_mul hm (mul_le_mul_of_nonneg_left hl' (by positivity))
          (mul_nonneg (by positivity) (zero_le_one.trans h')) hw.le)
    nlinarith only [hC,mul_le_mul_of_nonneg_left (h'.trans hl') hw.le]
  have hPower := growingDensity_badBuffer_power_le_scale hw hLarge hLow
  refine (mul_le_mul hRatio hPower (by positivity) (Real.exp_nonneg _)).trans_eq ?_
  unfold probeBufferLoss w
  rw [← Real.exp_add]
  congr 1
  ring

end NHBandPoisson

