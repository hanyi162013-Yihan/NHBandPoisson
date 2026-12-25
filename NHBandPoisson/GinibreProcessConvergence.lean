module

public import NHBandPoisson.RingGinibreLimitFromCorrelations

/-! From the window estimate to the uniform total variation and vague
convergence clauses of Theorem 1.5. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology CompactlySupported

namespace NHBandPoisson

theorem PlanarVagueMeasure.laplace_restrict_of_tsupport_subset
    (p : PlanarVagueMeasure) (f : PlanarLaplaceTest) {B : Set ℂ}
    (hB : MeasurableSet B) (hS : tsupport (f.val : ℂ → ℝ) ⊆ B) :
    (PlanarVagueMeasure.laplace (p.restrict B) f : ℝ) =
      (PlanarVagueMeasure.laplace p f : ℝ) := by
  have hEq : B.indicator (f.val : ℂ → ℝ) = f.val := by
    funext z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      exact (image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hS h))).symm
  change Real.exp (-(∫ z, f.val z ∂p.measure.restrict B)) = Real.exp (-(∫ z, f.val z ∂p.measure))
  rw [← integral_indicator hB,hEq]

theorem eventually_uniform_ringGinibreWindowVariation_of_correlationData
    {W L : ℕ → ℕ} {δ : ℝ} (h : RingGinibreCorrelationData W L δ)
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    {G : ProbabilityMeasure PlanarVagueMeasure} (hG : HasGinibreWindowLaws G)
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ bulk δ, ∀ E : Set PlanarVagueMeasure, MeasurableSet E →
      |((scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
        (ginibreUnfoldingScale (W n) (L n)) a : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)).real E -
        ((G : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)).real E| < ε := by
  filter_upwards [eventually_uniform_ringGinibreWindowTests_of_correlationData h
    (tendsto_ginibreCorrelationErrorScale_zero W L hWide) hG hB hBound hε] with n hn a ha E hE
  let f := E.indicator (fun _ : PlanarVagueMeasure ↦ (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hE
  have hf₀ (p : PlanarVagueMeasure) : 0 ≤ f p ∧ f p ≤ 1 := by
    by_cases hp : p ∈ E <;> simp [f,hp]
  rw [← integral_indicator_one hE,← integral_indicator_one hE]
  change |(∫ p, f p ∂(_ : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)) -
    (∫ p, f p ∂(G : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))| < ε
  have hM := PlanarVagueMeasure.measurable_restrict hB
  rw [integral_map hM.aemeasurable hf.aestronglyMeasurable,
    integral_map hM.aemeasurable hf.aestronglyMeasurable]
  exact hn a ha f hf hf₀

theorem tendsto_ringGinibrePointProcess_of_correlationData
    {W L : ℕ → ℕ} {δ : ℝ} (h : RingGinibreCorrelationData W L δ)
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    {G : ProbabilityMeasure PlanarVagueMeasure} (hG : HasGinibreWindowLaws G)
    (hReg : (G : Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen)
    (a : ℕ → ℂ) (ha : ∀ n, a n ∈ bulk δ) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (ginibreUnfoldingScale (W n) (L n)) (a n)) atTop (𝓝 G) := by
  apply PlanarVagueMeasure.tendsto_of_laplace hReg
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := tsupport (f.val : ℂ → ℝ)
  have hB : IsCompact B := f.val.hasCompactSupport
  let F (p : PlanarVagueMeasure) := (PlanarVagueMeasure.laplace p f : ℝ)
  have hF : Measurable F := (continuous_subtype_val.comp
    ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)).measurable
  have hF₀ (p : PlanarVagueMeasure) : 0 ≤ F p ∧ F p ≤ 1 := (PlanarVagueMeasure.laplace p f).property
  filter_upwards [eventually_uniform_ringGinibreWindowTests_of_correlationData h
    (tendsto_ginibreCorrelationErrorScale_zero W L hWide) hG hB.isClosed.measurableSet hB.isBounded hε]
    with n hn
  have hEq (p : PlanarVagueMeasure) : F (p.restrict B) = F p :=
    PlanarVagueMeasure.laplace_restrict_of_tsupport_subset p f hB.isClosed.measurableSet Subset.rfl
  exact (by simpa only [Real.dist_eq, hEq] using hn (a n) (ha n) F hF hF₀)

end NHBandPoisson
