module

public import NHBandPoisson.CrossoverPositiveClippedPressure
public import NHBandPoisson.CrossoverPositiveLikelihoodTail
public import NHBandPoisson.CrossoverUnclippedLikelihoodTest

/-! Integrating the true positive likelihood gives the same Gaussian
pressure factor and closed path limit throughout the critical regime. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "U[" k "," n "]" => GinibreHermitianComponent (k+1) → RingIncrements (n+1)
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)

set_option maxHeartbeats 6700000 in
theorem exists_tendsto_crossoverPositiveTrueLikelihoodTests_and_reference_with_variance
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 1-δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℕ) (hW : ∀ n, 0 < W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / (W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) :
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Z n (u : U[k,l n]) := -(W n:ℝ) * ginibreFrameExactClosedRemainder (q n) u
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]),
      (σ:ℝ)=crossoverPositiveWickVariance k q₀ ∧
      Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ f : BoundedContinuousFunction X[k+1] ℂ,
        Tendsto (fun n ↦ ∫ u, (Real.exp (Z n u):ℂ) * f (Y n u)
          ∂(μ n : Measure U[k,l n])) atTop
          (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)
            * ∫ x, f x ∂(Q : Measure X[k+1]))) := by
  intro μ Z Y
  let w (n : ℕ) := (W n:ℝ)
  have hw (n : ℕ) : 0 < w n := by
    change (0:ℝ) < (W n:ℝ)
    exact_mod_cast hW n
  have hq₁ : q₀ < 1 := by linarith only [hq₀',hδ]
  obtain ⟨ε₀,hε₀,σ,Q,hVariance,hReference,hClip⟩ :=
    exists_tendsto_crossoverPositiveClippedLikelihoodTests_and_reference_with_variance
    k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL w hw hWide hτ hRatio hFin
  obtain ⟨ε₁,C,hε₁,hC,hMom⟩ := exists_lintegral_crossoverNormalizedQuadraticCutoffLikelihood_le
    q hq₀ hq₁ hδ hδ' hq hBulk hQL l hL w hw hτ hRatio k 2 hFin
  let ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀ hε₁
  let A (n : ℕ) : Set U[k,l n] := ginibreFrameClippingBox ε
  let E (n : ℕ) (u : U[k,l n]) := Real.exp (Z n u)
  let M n := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (w n) (hFin n)
  let ν n := ginibreFrameQuadraticTangentMeasure k (l n) (q n) (w n)
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_ginibreFrameClippingBox ε
  have hZ (n : ℕ) : Measurable (Z n) := (measurable_ginibreFrameExactClosedRemainder _).const_mul _
  have hE (n : ℕ) : Measurable (E n) := Real.continuous_exp.measurable.comp (hZ n)
  have hY (n : ℕ) : Measurable (Y n) := measurable_crossoverClosedTangentStatePath _ _
  have hRatio' : ∀ᶠ n in atTop, ((l n+1:ℕ):ℝ)/(W n:ℝ) ≤ τ+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)
  have hOff := tendsto_lintegral_crossoverPositiveExactLikelihood_offBox k q
    hδ hδ' (show 0<τ+1 by positivity) hε hq hBulk l W hL hWide hRatio'
  change Tendsto (fun n ↦ ∫⁻ u in (A n)ᶜ, ENNReal.ofReal (E n u) ∂ν n) atTop (𝓝 0) at hOff
  obtain ⟨P,hP,hPath⟩ := exists_limit_crossoverQuadraticFramePathMeasure q hq₀ hq₁ hδ hδ'
    hq hBulk hQL l hL w hw hτ hRatio k
  have hMass : Tendsto (fun n ↦ (M n).mass) atTop (𝓝 P.mass) := by
    simpa only [Function.comp_def,crossoverQuadraticFramePathMeasure_mass] using
      FiniteMeasure.continuous_mass.continuousAt.tendsto.comp (hPath hFin).1
  have hPos : 0 < P.mass := pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff P).mpr hP)
  obtain ⟨m,hm,hmP⟩ := exists_between hPos
  have hOff' : Tendsto (fun n ↦ ∫⁻ u in (A n)ᶜ, ENNReal.ofReal (E n u)
      ∂(μ n : Measure U[k,l n])) atTop (𝓝 0) := by
    let D : ℝ≥0∞ := (↑(m⁻¹) : ℝ≥0∞)
    have hU := (ENNReal.continuous_const_mul (a := D) ENNReal.coe_ne_top).continuousAt.tendsto.comp hOff
    have hLim : Tendsto (fun n ↦ D * ∫⁻ u in (A n)ᶜ, ENNReal.ofReal (E n u) ∂ν n) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero,D] using hU
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hMass.eventually_const_le hmP] with n hn
    change (∫⁻ u in (A n)ᶜ, ENNReal.ofReal (E n u) ∂((M n).normalize : Measure _)) ≤ _
    rw [(M n).toMeasure_normalize_eq_of_nonzero
      (crossoverQuadraticFrameArrayMeasure_ne_zero k (l n) (q n) (w n) (hFin n)),
      Measure.restrict_smul,lintegral_smul_measure]
    change (↑((M n).mass⁻¹) : ℝ≥0∞)*(∫⁻ u in (A n)ᶜ, ENNReal.ofReal (E n u) ∂ν n) ≤ _
    exact mul_le_mul' (ENNReal.coe_le_coe.mpr (inv_anti₀ hm hn)) le_rfl
  have hFinite : ∀ᶠ n in atTop, (∫⁻ u in A n, ENNReal.ofReal (E n u)
      ∂(μ n : Measure U[k,l n])) < ⊤ := by
    filter_upwards [hMom hε (min_le_right _ _)] with n hn
    let f (u : U[k,l n]) :=
      ENNReal.ofReal (Real.exp (-2*w n*ginibreFrameExactClosedRemainder (q n) u))
    have hf : Measurable f := (Real.continuous_exp.measurable.comp
      ((measurable_ginibreFrameExactClosedRemainder _).const_mul _)).ennreal_ofReal
    have hB (u : U[k,l n]) : ENNReal.ofReal (E n u) ≤ 1+f u := by
      change ENNReal.ofReal (E n u) ≤ 1+ENNReal.ofReal (Real.exp
        (-2*w n*ginibreFrameExactClosedRemainder (q n) u))
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have he : Real.exp (-2*w n*ginibreFrameExactClosedRemainder (q n) u) = (E n u)^2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        unfold Z w
        push_cast
        ring
      rw [he]
      nlinarith only [sq_nonneg (E n u-1/2)]
    refine (lintegral_mono hB).trans_lt ?_
    rw [lintegral_add_left measurable_const,lintegral_const,one_mul]
    have hM : ((μ n : Measure U[k,l n]).restrict (A n)) univ ≤ 1 :=
      (Measure.restrict_apply_le _ _).trans_eq (measure_univ : (μ n : Measure U[k,l n]) univ = 1)
    exact (add_le_add hM hn).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.ofReal_lt_top⟩)
  refine ⟨σ,Q,hVariance,hReference,fun f ↦ ?_⟩
  exact tendsto_crossoverUnclippedLikelihoodTest (fun n ↦ (μ n : Measure U[k,l n])) Y E
    hY hE (fun _ _ ↦ Real.exp_nonneg _) A hA hFinite hOff' f
    (hClip hε (min_le_left _ _) f)

theorem exists_tendsto_crossoverPositiveTrueLikelihoodTests_and_reference
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 1-δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℕ) (hW : ∀ n, 0 < W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / (W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) :
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Z n (u : U[k,l n]) := -(W n:ℝ) * ginibreFrameExactClosedRemainder (q n) u
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]),
      Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ f : BoundedContinuousFunction X[k+1] ℂ,
        Tendsto (fun n ↦ ∫ u, (Real.exp (Z n u):ℂ) * f (Y n u)
          ∂(μ n : Measure U[k,l n])) atTop
          (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)
            * ∫ x, f x ∂(Q : Measure X[k+1]))) := by
  intro μ Z Y
  obtain ⟨σ,Q,_,hReference,h⟩ := exists_tendsto_crossoverPositiveTrueLikelihoodTests_and_reference_with_variance k q hq₀ hq₀'
    hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  exact ⟨σ,Q,hReference,h⟩

theorem exists_tendsto_crossoverPositiveTrueLikelihoodTests
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 1-δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℕ) (hW : ∀ n, 0 < W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / (W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) :
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Z n (u : U[k,l n]) := -(W n:ℝ) * ginibreFrameExactClosedRemainder (q n) u
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]),
      ∀ f : BoundedContinuousFunction X[k+1] ℂ,
        Tendsto (fun n ↦ ∫ u, (Real.exp (Z n u):ℂ) * f (Y n u)
          ∂(μ n : Measure U[k,l n])) atTop
          (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)
            * ∫ x, f x ∂(Q : Measure X[k+1]))) := by
  intro μ Z Y
  obtain ⟨σ,Q,_,hTest⟩ := exists_tendsto_crossoverPositiveTrueLikelihoodTests_and_reference
    k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  exact ⟨σ,Q,hTest⟩

end NHBandPoisson
