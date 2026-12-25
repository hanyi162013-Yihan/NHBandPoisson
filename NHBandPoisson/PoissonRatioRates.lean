module

public import NHBandPoisson.PoissonRatioSlopes

/-! Absorb the cubic error uniformly in the distance. This gives a
fixed forward decay rate and an inverse bound independent of W on
each window of radius W. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem eventually_probeRatioRemainder (C : ℝ) :
    ∀ᶠ W : ℕ in atTop, C * probeRatioRemainder W ≤ 1/32 := by
  have ht := (tendsto_openPathLogCubeCutoff_pow_div_sqrt
    (W:=fun W ↦ (W:ℝ)) tendsto_natCast_atTop_atTop 3).const_mul C
  rw [mul_zero] at ht
  exact ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/32))

theorem probeRatioScale_bounds {W q δ : ℝ} (hw : 0<W) (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) :
    0 < probeRatioScale W q ∧ W*(2*δ/3) ≤ probeRatioScale W q ∧ probeRatioScale W q ≤ W := by
  have hlo : W*(2*δ/3) ≤ probeRatioScale W q :=
    mul_le_mul_of_nonneg_left (by linarith [hq.2] : 2*δ/3 ≤ 2*(1-q)/3) hw.le
  exact ⟨lt_of_lt_of_le (by positivity) hlo,hlo,
    mul_le_of_le_one_right hw.le (by linarith [hq.1] : 2*(1-q)/3 ≤ 1)⟩

theorem probeRatioGain_forward {W q p C d δ : ℝ} (hw : 0<W) (hδ : 0<δ)
    (hq : q ∈ Icc 0 (1-δ)) (hd : 0≤d) (hp : p = 1/2 ∨ p = 3/4)
    (hε : C * probeRatioRemainder W ≤ 1/32) :
    2 * Real.exp (-probeRatioGain W q p C d) ≤
      2 * Real.exp (2*C) * Real.exp (-((1/32)/W) * d) := by
  have hb : 1/16 ≤ probeTiltBracket p := by
    rcases hp with rfl|rfl <;> norm_num [probeTiltBracket]
  obtain ⟨ha,_,ha'⟩ := probeRatioScale_bounds hw hδ hq
  have h := mul_le_mul (div_le_div_of_nonneg_left hd ha ha') hb
    (by norm_num : (0:ℝ)≤1/16) (div_nonneg hd ha.le)
  have he := mul_le_mul_of_nonneg_right hε (div_nonneg hd hw.le)
  rw [mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  rw [show -((1/32)/W)*d = -(1/32)*(d/W) by ring,probeRatioGain]
  linarith only [h,he]

theorem probeRatioGain_inverse {W q C d δ : ℝ} (hw : 0<W) (hδ : 0<δ)
    (hq : q ∈ Icc 0 (1-δ)) (hd : 0≤d) (hd' : d≤W)
    (hε : C * probeRatioRemainder W ≤ 1/32) :
    2 * Real.exp (-probeRatioGain W q (-1/2) C d) ≤
      2 * Real.exp (2*C + 1 + 1/δ) := by
  obtain ⟨ha,ha',_⟩ := probeRatioScale_bounds hw hδ hq
  have h : d / probeRatioScale W q ≤ 3/(2*δ) := by
    refine (div_le_div_of_nonneg_left hd (by positivity) ha').trans ?_
    exact (div_le_div_of_nonneg_right hd' (by positivity : 0≤W*(2*δ/3))).trans_eq
      (by field_simp)
  have he := (mul_le_mul_of_nonneg_right hε (div_nonneg hd hw.le)).trans
    (mul_le_of_le_one_right (by norm_num) ((div_le_one hw).mpr hd'))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,probeRatioGain,probeTiltBracket_values.2.2]
  rw [show 3/(2*δ) = 3/2*(1/δ) by ring] at h
  linarith only [h,he,show 0 < 1/δ by positivity]

end NHBandPoisson

