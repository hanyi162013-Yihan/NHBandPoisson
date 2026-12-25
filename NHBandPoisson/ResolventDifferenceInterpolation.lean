module

public import NHBandPoisson.ResolventRestrictionMoment

/-! Interpolate a small fractional moment of a diagonal difference
with the uniform three-halves moment. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_le_interpolate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ≥0∞) (hf : Measurable f) {r s : ℝ} (hr : 0≤r) (hr' : r<1) (hs : 1<s) :
    (∫⁻ ω, f ω ∂μ) ≤ (∫⁻ ω, (f ω)^r ∂μ)^((s-1)/(s-r)) *
      (∫⁻ ω, (f ω)^s ∂μ)^(1-(s-1)/(s-r)) := by
  let t := (s-1)/(s-r)
  have hD : 0<s-r := by linarith
  have ht : 0≤t := div_nonneg (by linarith) hD.le
  have ht' : t≤1 := (div_le_one₀ hD).mpr (by linarith)
  have hs₀ : 0≤s := by linarith
  have hW : r*t+s*(1-t)=1 := by unfold t; field_simp [hD.ne']; ring
  calc
    _ = ∫⁻ ω, ((f ω)^r)^t * ((f ω)^s)^(1-t) ∂μ := by
      apply lintegral_congr
      intro ω
      rw [← ENNReal.rpow_mul,← ENNReal.rpow_mul,
        ← ENNReal.rpow_add_of_nonneg (r*t) (s*(1-t)) (by positivity) (by positivity),
        hW,ENNReal.rpow_one]
    _ ≤ _ := ENNReal.lintegral_mul_norm_pow_le (hf.pow_const r).aemeasurable
      (hf.pow_const s).aemeasurable ht (sub_nonneg.mpr ht') (by ring)

theorem scalarSquarePower_sub_threeQuarters_le (u v : ℂ) :
    scalarSquarePower (3/4) (u-v) ≤ 4*(scalarSquarePower (3/4) u + scalarSquarePower (3/4) v) := by
  let a := ‖u‖
  let b := ‖v‖
  let p : ℝ := 3/2
  have ha : 0≤a := norm_nonneg _
  have hb : 0≤b := norm_nonneg _
  have hc : 0≤max a b := ha.trans (le_max_left ..)
  have h : ‖u-v‖ ≤ 2*max a b := (norm_sub_le u v).trans (by
    nlinarith [le_max_left a b,le_max_right a b])
  have hp : 0≤p := by unfold p; norm_num
  have h2 : (2:ℝ)^p ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by unfold p; norm_num : p≤2)).trans_eq (by norm_num)
  have hmax : ((max a b)^p) ≤ a^p+b^p := by
    rw [Real.rpow_max ha hb hp]
    exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg hb _))
      (le_add_of_nonneg_left (Real.rpow_nonneg ha _))
  simp only [scalarSquarePower_eq_ofReal_norm_rpow,show (2:ℝ)*(3/4)=p by unfold p; norm_num]
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
    ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2*max a b)^p := Real.rpow_le_rpow (norm_nonneg _) h hp
    _ = (2:ℝ)^p * (max a b)^p := Real.mul_rpow (by norm_num) hc
    _ ≤ _ := mul_le_mul h2 hmax (by positivity) (by norm_num)

theorem lintegral_ofReal_norm_le_of_two_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℂ) (hf : Measurable f) {q : ℝ} (hq : 0<q) (hq' : q<1/2) :
    (∫⁻ ω, ENNReal.ofReal ‖f ω‖ ∂μ)≤
      (∫⁻ ω, scalarSquarePower q (f ω) ∂μ)^((1/2 : ℝ)/(3/2-2*q)) *
      (∫⁻ ω, scalarSquarePower (3/4) (f ω) ∂μ)^(1-(1/2 : ℝ)/(3/2-2*q)) := by
  let F (ω : Ω) := ENNReal.ofReal ‖f ω‖
  have hF : Measurable F := ENNReal.measurable_ofReal.comp hf.norm
  have hS (ω : Ω) (p : ℝ) (hp : 0≤p) : (F ω)^(2*p)=scalarSquarePower p (f ω) := by
    unfold F
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),scalarSquarePower_eq_ofReal_norm_rpow]
  have h := lintegral_le_interpolate μ F hF (show 0≤2*q by positivity)
    (show 2*q<1 by linarith) (by norm_num : (1:ℝ)<3/2)
  have he (ω : Ω) : (F ω)^((3/2):ℝ)=scalarSquarePower (3/4) (f ω) := by
    simpa only [show (2:ℝ)*(3/4)=3/2 by norm_num] using hS ω (3/4) (by norm_num)
  simpa only [hS _ q hq.le,he,show (3/2:ℝ)-1=1/2 by norm_num] using h

end NHBandPoisson
