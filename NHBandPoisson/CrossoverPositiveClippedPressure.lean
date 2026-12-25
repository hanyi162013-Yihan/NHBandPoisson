module

public import NHBandPoisson.CrossoverClippedLikelihoodTestLimit
public import NHBandPoisson.CrossoverCriticalQuadraticCutoff
public import NHBandPoisson.CrossoverGaussianLikelihoodMean
public import NHBandPoisson.CrossoverPositiveLogLikelihoodLimit

/-! Integrating the exact positive likelihood on the clipping box
gives the Gaussian pressure factor against bounded closed-path tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "U[" k "," n "]" => GinibreHermitianComponent (k+1) → RingIncrements (n+1)
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)

set_option maxHeartbeats 7900000 in
theorem exists_tendsto_crossoverPositiveClippedLikelihoodTests_and_reference_with_variance
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 1-δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) :
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Z n (u : U[k,l n]) := -W n * ginibreFrameExactClosedRemainder (q n) u
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    ∃ ε₀ > 0, ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]),
      (σ:ℝ)=crossoverPositiveWickVariance k q₀ ∧
      Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ f : BoundedContinuousFunction X[k+1] ℂ,
        Tendsto (fun n ↦ ∫ u in ginibreFrameClippingBox ε, (Real.exp (Z n u):ℂ) * f (Y n u)
          ∂(μ n : Measure U[k,l n])) atTop
          (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)
            * ∫ x, f x ∂(Q : Measure X[k+1]))) := by
  intro μ Z Y
  have hq₁ : q₀ < 1 := by linarith only [hq₀',hδ]
  obtain ⟨ε₀,C,hε₀,hC,hBound⟩ := exists_lintegral_crossoverNormalizedQuadraticCutoffLikelihood_le
    q hq₀ hq₁ hδ hδ' hq hBulk hQL l hL W hW hτ hRatio k 2 hFin
  obtain ⟨σ,Q,hVariance,hLog⟩ := exists_tendsto_crossoverPositiveLogLikelihoodAndState_with_variance k q hq₀ hq₀'
    hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  have hY (n : ℕ) : Measurable (Y n) := measurable_crossoverClosedTangentStatePath _ _
  have hZ (n : ℕ) : Measurable (Z n) := (measurable_ginibreFrameExactClosedRemainder _).const_mul _
  have hReference : Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 Q) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hLog continuous_snd
    rw [ProbabilityMeasure.map_snd_prod] at h
    refine h.congr fun n ↦ ?_
    rw [probabilityMeasure_map_comp _ ((hZ n).prodMk (hY n)) measurable_snd]
    rfl
  refine ⟨ε₀,hε₀,σ,Q,hVariance,hReference,?_⟩
  intro ε hε hCut f
  let A (n : ℕ) : Set U[k,l n] := ginibreFrameClippingBox ε
  let b := τ*crossoverStationaryQuarticMean k q₀
  let G := (zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ -Real.sqrt τ*x-b)
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_ginibreFrameClippingBox ε
  have hTail := tendsto_measureReal_crossoverQuadraticClippingBox_compl q hq₀ hq₁ hδ hδ'
    hq hBulk hQL l hL W hW hWide hτ hRatio k hFin hε
  have hSq : ∀ᶠ n in atTop, Integrable (fun u ↦ ((A n).indicator (fun x ↦ Real.exp (Z n x)) u)^2)
        (μ n : Measure (U[k,l n])) ∧
      (∫ u, ((A n).indicator (fun x ↦ Real.exp (Z n x)) u)^2 ∂(μ n : Measure (U[k,l n]))) ≤ C := by
    filter_upwards [hBound hε hCut] with n hn
    let w := (A n).indicator (fun x ↦ Real.exp (Z n x))
    have hw : Measurable w := (Real.continuous_exp.measurable.comp (hZ n)).indicator (hA n)
    have hNN : ∀ᵐ x ∂(μ n : Measure (U[k,l n])), 0 ≤ w x ^ 2 := ae_of_all _ fun _ ↦ sq_nonneg _
    have hI : (∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂(μ n : Measure (U[k,l n]))) ≤ ENNReal.ofReal C := by
      have he : (fun x ↦ ENNReal.ofReal (w x ^ 2)) =
          (A n).indicator (fun x ↦ ENNReal.ofReal (Real.exp (-2*W n*ginibreFrameExactClosedRemainder (q n) x))) := by
        funext x
        by_cases hx : x ∈ A n
        · rw [show w x = _ from indicator_of_mem hx _, indicator_of_mem hx, ← Real.exp_nat_mul]
          congr 2
          unfold Z
          push_cast
          ring
        · rw [show w x = _ from indicator_of_notMem hx _, indicator_of_notMem hx]
          norm_num
      rw [he,lintegral_indicator (hA n)]
      exact hn
    have hMeas := (hw.pow_const (2:ℕ)).aestronglyMeasurable (μ := (μ n : Measure (U[k,l n])))
    have hInt := (lintegral_ofReal_ne_top_iff_integrable hMeas hNN).mp
      (ne_of_lt (hI.trans_lt ENNReal.ofReal_lt_top))
    refine ⟨hInt,?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hNN hMeas]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hI).trans_eq (ENNReal.toReal_ofReal hC.le)
  have h := tendsto_crossoverClippedLikelihoodTest μ Y Z hY hZ A hA hTail Q G hLog hSq f
  rw [integral_exp_crossoverShiftedGaussianLog σ hτ.le b,
    show -b+τ*(σ:ℝ)/2 = τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2) by unfold b; ring] at h
  refine h.congr fun n ↦ ?_
  rw [← integral_indicator (hA n)]
  apply integral_congr_ae
  exact ae_of_all _ fun u ↦ by
    by_cases hu : u ∈ A n <;> simp [hu]

theorem exists_tendsto_crossoverPositiveClippedLikelihoodTests_and_reference
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 1-δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) :
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Z n (u : U[k,l n]) := -W n * ginibreFrameExactClosedRemainder (q n) u
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    ∃ ε₀ > 0, ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]),
      Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ f : BoundedContinuousFunction X[k+1] ℂ,
        Tendsto (fun n ↦ ∫ u in ginibreFrameClippingBox ε, (Real.exp (Z n u):ℂ) * f (Y n u)
          ∂(μ n : Measure U[k,l n])) atTop
          (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)
            * ∫ x, f x ∂(Q : Measure X[k+1]))) := by
  intro μ Z Y
  obtain ⟨ε₀,hε₀,σ,Q,_,hReference,h⟩ := exists_tendsto_crossoverPositiveClippedLikelihoodTests_and_reference_with_variance k q hq₀ hq₀'
    hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  exact ⟨ε₀,hε₀,σ,Q,hReference,h⟩

theorem exists_tendsto_crossoverPositiveClippedLikelihoodTests
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 1-δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) :
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Z n (u : U[k,l n]) := -W n * ginibreFrameExactClosedRemainder (q n) u
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    ∃ ε₀ > 0, ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]),
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ f : BoundedContinuousFunction X[k+1] ℂ,
        Tendsto (fun n ↦ ∫ u in ginibreFrameClippingBox ε, (Real.exp (Z n u):ℂ) * f (Y n u)
          ∂(μ n : Measure U[k,l n])) atTop
          (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)
            * ∫ x, f x ∂(Q : Measure X[k+1]))) := by
  intro μ Z Y
  obtain ⟨ε₀,hε₀,σ,Q,_,hTest⟩ :=
    exists_tendsto_crossoverPositiveClippedLikelihoodTests_and_reference k q hq₀ hq₀'
      hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  exact ⟨ε₀,hε₀,σ,Q,hTest⟩

end NHBandPoisson
