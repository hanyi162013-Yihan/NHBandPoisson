module

public import NHBandPoisson.CrossoverSourcePositiveTrueShiftedTests

/-! The true translated positive normalization converges to a strictly
positive scalar, giving the normalized continuum source-weighted tests. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal NNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => (C(unitInterval,Fin k→ℝ) × C(unitInterval,Fin k→Fin k→ℂ))
local notation "U[" k "," l "]" => (GinibreHermitianComponent k→RingIncrements (l+1))

set_option maxHeartbeats 13500000 in
theorem exists_tendsto_crossoverPositiveTrueNormalizedShiftedSourceTests (k : ℕ)
    (a : ℕ→ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : ∀ n, ‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (l W : ℕ→ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (‖a n‖^2) (W n) univ<⊤)
    (T : M[k+1]) (hTrace : T.trace=0) (hUpper : T.IsUpperTriangular) :
    let q n := ‖a n‖^2
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    let L n (u : U[k+1,l n]) := Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u) *
      Real.exp (crossoverSourcePositiveShiftedExponent (W n:ℝ) (a n) T u)
    let Z n := ∫ u,L n u ∂(μ n : Measure U[k+1,l n])
    ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]),
      let M₀ := ∫ x,Real.exp (-crossoverSourcePositiveContinuumCost T x) ∂(Q : Measure X[k+1])
      (σ:ℝ)=crossoverPositiveWickVariance k q₀ ∧ 0<M₀ ∧
      Tendsto Z atTop (𝓝 (Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2))*M₀)) ∧
      (∀ᶠ n in atTop, Integrable (L n) (μ n : Measure U[k+1,l n]) ∧ 0<Z n) ∧
      ∀ ψ : BoundedContinuousFunction X[k+1] ℂ,
        Tendsto (fun n ↦ (∫ u, (L n u:ℂ)*ψ (Y n u) ∂(μ n : Measure U[k+1,l n]))/(Z n:ℂ)) atTop
          (𝓝 ((∫ x, crossoverSourcePositiveContinuumWeight T x*ψ x ∂(Q : Measure X[k+1]))/(M₀:ℂ))) := by
  intro q μ Y L Z
  obtain ⟨σ,Q,hσ,_,hTest⟩ := exists_tendsto_crossoverPositiveTrueShiftedSourceTests k a hq₀ hδ hδ' hBulk hQL
    l W hL hW hWide hτ hRatio hFin T hTrace hUpper
  let p := Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2))
  let w (x : X[k+1]) := Real.exp (-crossoverSourcePositiveContinuumCost T x)
  let M₀ := ∫ x,w x ∂(Q : Measure X[k+1])
  have hp : 0<p := Real.exp_pos _
  have hInt : Integrable w (Q : Measure X[k+1]) := by
    have hM : Measurable w := (continuous_crossoverSourcePositiveContinuumCost T).measurable.neg.exp
    refine (integrable_const (1:ℝ)).mono' hM.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (crossoverSourcePositiveContinuumCost_nonneg T x))
  have hP : 0<M₀ := integral_exp_pos hInt
  let one := BoundedContinuousFunction.const X[k+1] (1:ℂ)
  have hOne := hTest one
  change Tendsto (fun n ↦ ∫ u,(L n u:ℂ)*one (Y n u) ∂(μ n : Measure U[k+1,l n])) atTop
    (𝓝 ((p:ℂ)*(∫ x,(w x:ℂ)*one x ∂(Q : Measure X[k+1])))) at hOne
  have hDen : Tendsto (fun n ↦ (Z n:ℂ)) atTop (𝓝 ((p*M₀:ℝ):ℂ)) := by
    simpa only [one,BoundedContinuousFunction.const_apply,mul_one,integral_complex_ofReal,Complex.ofReal_mul,M₀,Z] using hOne
  have hMass : Tendsto Z atTop (𝓝 (p*M₀)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hDen
    simpa only [Function.comp_def,Complex.ofReal_re] using h
  refine ⟨σ,Q,hσ,hP,hMass,?_,?_⟩
  · filter_upwards [hMass.eventually_const_lt (half_lt_self (mul_pos hp hP))] with n hn
    have hZ : 0<Z n := (half_pos (mul_pos hp hP)).trans hn
    refine ⟨?_,hZ⟩
    by_contra! hI
    exact hZ.ne' (integral_undef hI)
  · intro ψ
    have hNum : Tendsto (fun n ↦ ∫ u,(L n u:ℂ)*ψ (Y n u) ∂(μ n : Measure U[k+1,l n])) atTop
      (𝓝 ((p:ℂ)*(∫ x,crossoverSourcePositiveContinuumWeight T x*ψ x ∂(Q : Measure X[k+1])))) := hTest ψ
    have hNZ : ((p*M₀:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (mul_pos hp hP).ne'
    have h := hNum.div hDen hNZ
    rw [Complex.ofReal_mul,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hp.ne')] at h
    exact h

end NHBandPoisson
