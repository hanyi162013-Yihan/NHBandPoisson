module

public import NHBandPoisson.CrossoverPositiveTruePressure

/-! The true positive pressure is positive and finite, so the
normalized positive likelihood has the same limiting path tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "U[" k "," n "]" => GinibreHermitianComponent (k+1) → RingIncrements (n+1)
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)

theorem ginibreFrameQuadraticTangentMeasure_mass_lt_top (k l : ℕ)
    {q W δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : 0 ≤ q) (hBulk : q ≤ 1-δ) (hW : 0 < W) :
    ginibreFrameQuadraticTangentMeasure k l q W univ < ⊤ := by
  obtain ⟨C,hC,hBound⟩ := exists_ginibreFrameQuadraticTangentMeasure_univ_le
    (H := (l+1:ℝ)/W) hδ hδ' k
  exact (hBound hq hBulk hW le_rfl).trans_lt (lt_top_iff_ne_top.mpr hC)

set_option maxHeartbeats 4900000 in
theorem exists_tendsto_crossoverPositiveTrueNormalizedTests
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 1-δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℕ) (hW : ∀ n, 0 < W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / (W n:ℝ)) atTop (𝓝 τ)) :
    let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top k (l n) hδ hδ'
      (hq n) (hBulk n) (by exact_mod_cast hW n : 0 < (W n:ℝ))
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let E n (u : U[k,l n]) := Real.exp (-(W n:ℝ) * ginibreFrameExactClosedRemainder (q n) u)
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    let Z n := ∫ u, E n u ∂(μ n : Measure U[k,l n])
    ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]),
      Tendsto Z atTop (𝓝 (Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)))) ∧
      (∀ᶠ n in atTop, Integrable (E n) (μ n : Measure U[k,l n])) ∧
      ∀ f : BoundedContinuousFunction X[k+1] ℂ,
        Tendsto (fun n ↦ (∫ u, (E n u:ℂ) * f (Y n u) ∂(μ n : Measure U[k,l n]))/(Z n:ℂ))
          atTop (𝓝 (∫ x, f x ∂(Q : Measure X[k+1]))) := by
  intro hFin μ E Y Z
  obtain ⟨σ,Q,hTest⟩ := exists_tendsto_crossoverPositiveTrueLikelihoodTests
    k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  let p := Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2))
  have hp : 0 < p := Real.exp_pos _
  let f₁ := BoundedContinuousFunction.const X[k+1] (1:ℂ)
  have hOne := hTest f₁
  change Tendsto (fun n ↦ ∫ u, (E n u:ℂ)*f₁ (Y n u) ∂(μ n : Measure U[k,l n]))
    atTop (𝓝 ((p:ℂ)*(∫ x, f₁ x ∂(Q : Measure X[k+1])))) at hOne
  have hConst : (∫ x, f₁ x ∂(Q : Measure X[k+1])) = 1 := by
    simp [f₁,measureReal_def]
  have hDen : Tendsto (fun n ↦ (Z n:ℂ)) atTop (𝓝 (p:ℂ)) := by
    rw [hConst,mul_one] at hOne
    simpa only [f₁,BoundedContinuousFunction.const_apply,mul_one,integral_complex_ofReal,Z] using hOne
  have hMass : Tendsto Z atTop (𝓝 p) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hDen
    simpa only [Function.comp_def,Complex.ofReal_re] using h
  refine ⟨σ,Q,hMass,?_,?_⟩
  · filter_upwards [hMass.eventually_const_lt (half_lt_self hp)] with n hn
    by_contra! h
    change ¬Integrable (E n) (μ n : Measure U[k,l n]) at h
    have hZ : Z n = 0 := integral_undef h
    rw [hZ] at hn
    linarith only [hn,hp]
  · intro f
    have hNum : Tendsto (fun n ↦ ∫ u, (E n u:ℂ)*f (Y n u) ∂(μ n : Measure U[k,l n]))
      atTop (𝓝 ((p:ℂ)*(∫ x, f x ∂(Q : Measure X[k+1])))) := hTest f
    have hn : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have h := hNum.div hDen hn
    rw [mul_comm (p:ℂ),mul_div_cancel_right₀ _ hn] at h
    exact h

end NHBandPoisson
