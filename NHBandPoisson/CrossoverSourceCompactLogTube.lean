module

public import NHBandPoisson.CrossoverCompactBridgeMaxLog

/-! The moving compact log tube is valid for the particular clipped
logarithm chosen jointly with the source and the chart likelihood. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 4800000 in
theorem tendsto_measureReal_crossoverSourceCompact_maxLog_of_moment
    (k : ℕ) {T : ℝ} (hT : 0 < T)
    (l : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n + 2 : ℝ) * t n) atTop (𝓝 T))
    (ζ : G[k] → M[k]) (hζ : Measurable ζ) {C : ℝ} (hC : 0 ≤ C)
    (hForty : ∀ t : ℝ, 0 < t → t ≤ 1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ 40 η ∧ eLpNorm ζ 40 η ≤ ENNReal.ofReal (C * Real.sqrt t)) :
    let μ n := ginibreSpectralHeatBridge k (t n) (1 + l n)
    Tendsto (fun n ↦ (μ n).real {x | ∃ i, crossoverCompactMovingLogRadius (t n) < ‖ζ (x i)‖})
      atTop (𝓝 0) := by
  intro μ
  let η n := H[k].withDensity (ginibreSpectralHeatKernel k (t n))
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatStep k _ (ht n)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let f (n : ℕ) (u : G[k]) := ‖ζ u‖^40/(t n)^18
  have hNormMeas : Measurable (fun X : M[k] ↦ ‖X‖) :=
    (show Continuous (fun X : M[k] ↦ ‖X‖) from continuous_norm).measurable
  have hf (n : ℕ) : Measurable (f n) := ((hNormMeas.comp hζ).pow_const 40).div_const _
  have h₀ (n : ℕ) (u : G[k]) : 0≤f n u :=
    div_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (ht n).le _)
  have hLocal : ∀ᶠ n in atTop,Integrable (f n) (η n) ∧
      (∫ u,f n u ∂η n)≤C^40*(t n)^2 := by
    filter_upwards [ht₀.eventually_lt_const zero_lt_one] with n hn
    obtain ⟨hLp,hNorm⟩ := hForty (t n) (ht n) hn.le
    refine ⟨hLp.integrable_norm_pow'.div_const _,?_⟩
    change (∫ u,‖ζ u‖^40/(t n)^18 ∂η n)≤_
    rw [integral_div]
    apply (div_le_iff₀ (pow_pos (ht n) _)).mpr
    have hPow : (Real.sqrt (t n))^40=(t n)^20 := by
      rw [show (40:ℕ)=2*20 by decide,pow_mul,Real.sq_sqrt (ht n).le]
    have h := integral_norm_pow_le_of_eLpNorm_le_ofReal (η n) (by decide : 0<(40:ℕ))
      (mul_nonneg hC (Real.sqrt_nonneg _)) hLp hNorm
    rw [mul_pow,hPow] at h
    exact h.trans_eq (by ring)
  obtain ⟨hInt,hMean⟩ := tendsto_integral_crossoverCompactBridge_sum_nonneg_zero k l t ht ht₀ hT hTime f hf h₀
    (pow_nonneg hC 40) hLocal
  let F n (x : Fin (1+l n+1)→G[k]) := ∑ i,f n (x i)
  have hF (n : ℕ) (x : Fin (1+l n+1)→G[k]) : 0≤F n x := Finset.sum_nonneg fun i _ ↦ h₀ n (x i)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hMean
  filter_upwards [hInt] with n hn
  have hsupp : {x : Fin (1+l n+1)→G[k] | ∃ i,crossoverCompactMovingLogRadius (t n)<‖ζ (x i)‖}⊆
      {x | 1≤F n x} := by
    rintro x ⟨i,hi⟩
    have he : (crossoverCompactMovingLogRadius (t n))^40=(t n)^18 := by
      rw [crossoverCompactMovingLogRadius,← Real.rpow_natCast _ 40,← Real.rpow_mul (ht n).le,
        show (9/20:ℝ)*↑(40:ℕ)=↑(18:ℕ) by norm_num,Real.rpow_natCast]
    have hPow := pow_le_pow_left₀ (crossoverCompactMovingLogRadius_pos (ht n)).le hi.le 40
    rw [he] at hPow
    have hOne : 1≤f n (x i) := (le_div_iff₀ (pow_pos (ht n) _)).mpr (by simpa only [one_mul] using hPow)
    exact hOne.trans (Finset.single_le_sum (fun j _ ↦ h₀ n (x j)) (Finset.mem_univ i))
  refine (measureReal_mono hsupp (measure_ne_top _ _)).trans ?_
  have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hF n)) hn (1:ℝ)
  simpa only [one_mul] using hM

end NHBandPoisson
