module

public import NHBandPoisson.CrossoverPositivePressureContraction
public import NHBandPoisson.CrossoverConeQuadraticBridgeLimit
public import NHBandPoisson.CrossoverPositiveFrameContiguity

/-! The positive-frame partition has the explicit pressure limit,
since the unnormalized quadratic cone bridge has mass one. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

set_option maxHeartbeats 7500000 in
theorem tendsto_ginibreFrameTrueTangentMeasure_univ_eq_pressure
    (k : ℕ) (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀≤1-δ)
    (hδ : 0<δ) (hδ' : δ≤1) (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ ginibreFrameTrueTangentMeasure k (l n) (W n) (q n) univ)
      atTop (𝓝 (ENNReal.ofReal (Real.exp (τ*crossoverPositivePressure k q₀)))) := by
  let w n := (W n:ℝ)
  have hw (n : ℕ) : 0<w n := Nat.cast_pos.mpr (hW n)
  have hq₁ : q₀<1 := hq₀'.trans_lt (sub_lt_self _ hδ)
  have hFin (n : ℕ) : ginibreFrameQuadraticTangentMeasure k (l n) (q n) (w n) univ<⊤ :=
    ginibreFrameQuadraticTangentMeasure_univ_lt_top_of_bulk k (l n) (hq n)
      ((hBulk n).trans_lt (sub_lt_self _ hδ)) (hw n)
  let T := 3*τ/(2*(1-q₀))
  have hT : 0<T := div_pos (by positivity) (mul_pos (by norm_num) (sub_pos.mpr hq₁))
  let P n := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (w n) (hFin n)
  let μ n := (P n).normalize
  let L (n : ℕ) (u : U[k,l n]) := Real.exp (-(w n)*ginibreFrameExactClosedRemainder (q n) u)
  let c := Real.exp (τ*crossoverPositivePressure k q₀)
  have hc : 0<c := Real.exp_pos _
  have hMass₀ := tendsto_crossoverQuadraticFramePathMeasure_mass_one q hδ hq hBulk hQL
    l hL w hw hτ hRatio hT rfl k hFin
  have hMass : Tendsto (fun n ↦ ((P n).mass:ℝ)) atTop (𝓝 1) := by
    have h := NNReal.continuous_coe.continuousAt.tendsto.comp hMass₀
    simpa only [Function.comp_def,crossoverQuadraticFramePathMeasure_mass,NNReal.coe_one] using h
  obtain ⟨Q,_,H⟩ := exists_tendsto_crossoverPositiveTrueLikelihoodTests_contraction k q
    hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  have hC : Tendsto (fun n ↦ ((∫ u,L n u ∂(μ n:Measure U[k,l n]):ℝ):ℂ)) atTop (𝓝 (c:ℂ)) := by
    simpa only [BoundedContinuousFunction.const_apply,mul_one,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,
      one_smul,integral_complex_ofReal] using H (BoundedContinuousFunction.const X[k+1] (1:ℂ))
  have hL₀ : Tendsto (fun n ↦ ∫ u,L n u ∂(μ n:Measure U[k,l n])) atTop (𝓝 c) := by
    simpa only [Function.comp_def,Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hC
  have hTrue : Tendsto (fun n ↦ ∫ u,L n u ∂ginibreFrameQuadraticTangentMeasure k (l n) (q n) (w n))
      atTop (𝓝 c) := by
    have hProd := hMass.mul hL₀
    rw [one_mul] at hProd
    refine hProd.congr fun n ↦ ?_
    have hμ : ginibreFrameQuadraticTangentMeasure k (l n) (q n) (w n) =
        ((P n).mass:ℝ≥0∞) • (μ n:Measure U[k,l n]) :=
      congrArg (fun m : FiniteMeasure U[k,l n] ↦ (m:Measure U[k,l n])) (P n).self_eq_mass_smul_normalize
    rw [hμ,integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul]
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hTrue).congr' ?_
  filter_upwards [hTrue.eventually_const_lt hc] with n hn
  have hI : Integrable (L n) (ginibreFrameQuadraticTangentMeasure k (l n) (q n) (w n)) := by
    by_contra hi
    exact hn.ne' (integral_undef hi)
  rw [ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)

end NHBandPoisson
