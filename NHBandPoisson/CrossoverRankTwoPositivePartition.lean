module

public import NHBandPoisson.CrossoverPositiveFrameContiguity
public import NHBandPoisson.CrossoverPositiveRankTwoPressure
public import NHBandPoisson.CrossoverRankTwoQuadraticMass

/-! Absolute nonlinear positive-frame partition in rank two, including
the explicit central pressure in the original finite-frame measure. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))
local notation "X" => (C(unitInterval,Fin 2 → ℝ) × C(unitInterval,Fin 2 → Fin 2 → ℂ))

theorem tendsto_ginibreFrameTrueTangentMeasure_rankTwo_partition
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0 < W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ ginibreFrameTrueTangentMeasure 1 (l n) (W n) (q n) univ)
      atTop (𝓝 (ENNReal.ofReal (Real.exp (τ*crossoverPositivePressure 1 q₀)))) := by
  have hw n : 0 < (W n:ℝ) := by exact_mod_cast hW n
  have hFin k n := ginibreFrameQuadraticTangentMeasure_mass_lt_top k (l n) hδ hδ'
    (hq n) (hBulk n) (hw n)
  have hlim : q₀ ≤ 1-δ := le_of_tendsto hQL (.of_forall hBulk)
  let M n := crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n) (hFin 1 n)
  let μ n := ((M n).normalize : Measure U[l n])
  let L (n : ℕ) (u : U[l n]) := Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u)
  let p := Real.exp (τ*crossoverPositivePressure 1 q₀)
  have hM : Tendsto (fun n ↦ ((M n).mass:ℝ)) atTop (𝓝 1) := by
    simpa only [crossoverQuadraticFramePathMeasure_mass,M] using
      tendsto_crossoverRankTwoQuadraticMass_one q hq₀ (by linarith) hδ hδ' hq hBulk hQL l hL
        (fun n ↦ (W n:ℝ)) hw hτ hRatio (hFin 0) (hFin 1)
  obtain ⟨Q,_,hTest⟩ := exists_tendsto_crossoverPositiveTrueLikelihoodTests_contraction 1 q hq₀
    hlim hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio (hFin 1)
  have hC : Tendsto (fun n ↦ ((∫ u, L n u ∂μ n : ℝ):ℂ)) atTop (𝓝 (p:ℂ)) := by
    simpa only [μ,M,L,p,BoundedContinuousFunction.const_apply,mul_one,integral_complex_ofReal,
      integral_const,probReal_univ,one_smul] using hTest (BoundedContinuousFunction.const X (1:ℂ))
  have hN : Tendsto (fun n ↦ ∫ u, L n u ∂μ n) atTop (𝓝 p) := by
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.continuousAt.tendsto.comp hC
  have hR : Tendsto (fun n ↦ ∫ u,L n u ∂(M n : Measure U[l n])) atTop (𝓝 p) := by
    have hs n : (M n : Measure U[l n]) = ((M n).mass:ℝ≥0∞) • μ n :=
      congrArg (fun B : FiniteMeasure U[l n] ↦ (B : Measure U[l n])) (M n).self_eq_mass_smul_normalize
    simpa only [hs, integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul,one_mul] using hM.mul hN
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR).congr'
  filter_upwards [hR.eventually_const_lt (Real.exp_pos _)] with n hn
  have hI : Integrable (L n) (M n : Measure U[l n]) := by
    by_contra hi
    exact hn.ne' (integral_undef hi)
  rw [ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)

theorem tendsto_ginibreFrameTrueTangentMeasure_rankTwo_center
    (q : ℕ → ℝ) {δ τ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ) (hQL : Tendsto q atTop (𝓝 0))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0 < W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ ginibreFrameTrueTangentMeasure 1 (l n) (W n) (q n) univ)
      atTop (𝓝 (ENNReal.ofReal (Real.exp (τ*(5/3))))) := by
  simpa only [crossoverPositivePressure_critical_rank_two] using
    tendsto_ginibreFrameTrueTangentMeasure_rankTwo_partition q le_rfl hδ hδ' hq hBulk hQL l W
      hL hW hWide hτ hRatio

end NHBandPoisson
