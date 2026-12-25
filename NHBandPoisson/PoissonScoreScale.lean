module

public import NHBandPoisson.PoissonRatioSegment

/-! Uniform comparison between the Gibbs score threshold with n+1 ≤ W²
and the earlier logarithmic cutoff. The cubic remainder then has
exactly the normalization used in the translation argument. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeIncrementScale (w : ℝ) := openPathLogCubeCutoff w / Real.sqrt w

theorem probeIncrementScale_cube {w : ℝ} (hw : 0≤w) :
    probeIncrementScale w ^ 3 = probeRatioRemainder w / w := by
  rw [probeIncrementScale,div_pow,probeRatioRemainder,
    show Real.sqrt w ^ 3 = Real.sqrt w * w by
      rw [pow_succ,Real.sq_sqrt hw,mul_comm]]
  ring

theorem probeIncrementScale_lower {w : ℝ} (hw : 1≤w) : 1/w ≤ probeIncrementScale w := by
  have hn := zero_lt_one.trans_le hw
  have hs := Real.sqrt_pos.mpr hn
  have ht : Real.sqrt w ≤ w := by nlinarith [Real.sq_sqrt hn.le,Real.one_le_sqrt.mpr hw]
  exact (div_le_div_of_nonneg_left zero_le_one hs ht).trans
    (div_le_div_of_nonneg_right (one_le_openPathLogCubeCutoff hw) hs.le)

theorem probeScoreLevel_le (hw : 2≤W) (hn : 0<n) (hn' : n+1≤W^2)
    (he : openPathLogCubeCutoff W = Real.sqrt (144*Real.log W)) :
    probeScoreLevel W n ≤ 24 * probeIncrementScale W := by
  have hW : (2:ℝ)≤W := by exact_mod_cast hw
  have hw' : (1:ℝ)≤W := by linarith
  have hw0 : (0:ℝ)<W := by linarith
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hl : Real.log (8*(n:ℝ)) ≤ 5 * Real.log W := by
    have h8 : (8:ℝ) ≤ (W:ℝ)^3 := by
      exact (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hW 3)
    have h : 8*(n:ℝ) ≤ (W:ℝ)^5 := (mul_le_mul h8
      (show (n:ℝ) ≤ (W:ℝ)^2 by exact_mod_cast (show n ≤ W^2 by omega)) hn0.le
      (by positivity)).trans_eq (by ring)
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) h
  have hg : Real.sqrt (44*Real.log (8*(n:ℝ))/W) ≤ 2 * probeIncrementScale W := by
    have hn1 : 0 ≤ Real.log (8*(n:ℝ)) := Real.log_nonneg
      (by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn])
    rw [Real.sqrt_div (by positivity),probeIncrementScale,he,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hl' := Real.log_nonneg hw'
    have hh : 0 ≤ 144*Real.log W := by positivity
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hh]
    linarith
  have h₁ := probeIncrementScale_lower hw'
  unfold probeScoreLevel
  rw [show 22/(W:ℝ) = 22*(1/(W:ℝ)) by ring]
  linarith only [hg,h₁]

theorem eventually_probeIncrementScale (δ : ℝ) :
    ∃ M : ℕ, ∀ W : ℕ,M ≤ W → 2 ≤ W ∧
      openPathLogCubeCutoff W = Real.sqrt (144*Real.log W) ∧
      24 * probeIncrementScale W ≤ 1/4 ∧
      24002/δ * probeIncrementScale W ≤ 1 := by
  have ht := tendsto_openPathLogCubeCutoff_pow_div_sqrt
    (W:=fun W ↦ (W:ℝ)) tendsto_natCast_atTop_atTop 1
  simp only [pow_one] at ht
  have h1 := ht.const_mul 24
  have h2 := ht.const_mul (24002/δ)
  rw [mul_zero] at h1 h2
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2,
    eventually_openPathLogCubeCutoff_eq (W:=fun W ↦ (W:ℝ)) tendsto_natCast_atTop_atTop,
    h1.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/4)),h2.eventually (ge_mem_nhds zero_lt_one)]
    with W hW he ha hb
  exact ⟨hW,he,ha,hb⟩

end NHBandPoisson

