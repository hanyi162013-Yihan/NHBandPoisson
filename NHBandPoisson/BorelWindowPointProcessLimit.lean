module

public import NHBandPoisson.BandWindowConfiguration
public import NHBandPoisson.PoissonLaplaceFromCounts
public import NHBandPoisson.PlanarLaplaceConvergence

/-! The full restricted point-process law converges in the vague
topology for every fixed bounded Borel observation window. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal CompactlySupported BigOperators

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

noncomputable def scaledBandWindowConfigurationLaw {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) : ProbabilityMeasure PlanarVagueMeasure :=
  ⟨μ.map (scaledBandWindowConfiguration s z B),
    (Measure.isProbabilityMeasure_map_iff (measurable_scaledBandWindowConfiguration s z hB).aemeasurable).mpr
      inferInstance⟩

theorem laplace_scaledBandWindowConfiguration {W L : ℕ} (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) (A : BandMatrix W L) (f : PlanarLaplaceTest) :
    (laplace (scaledBandWindowConfiguration s z B A) f:ℝ)=
      Real.exp (-(∑ j,B.indicator (f.val:ℂ→ℝ) ((s:ℂ)*(orderedEigenvalues A j-z)))) := by
  let x := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  change Real.exp (-testIntegral f.val (configuration (windowState B x)))=_
  rw [testIntegral,measure_configuration_windowState_eq_restrict B hB,← integral_indicator hB]
  change Real.exp (-(∫ w,B.indicator (f.val:ℂ→ℝ) w ∂(∑ j,Measure.dirac (x j))))=_
  rw [integral_finsetSum_measure (fun _ _ ↦ integrable_dirac enorm_lt_top)]
  simp only [integral_dirac,x]

theorem integral_scaledBandWindowConfigurationLaw_laplace {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) (f : PlanarLaplaceTest) :
    (∫ p,(laplace p f:ℝ) ∂scaledBandWindowConfigurationLaw μ s z hB)=
      ∫ A,Real.exp (-(∑ j,B.indicator (f.val:ℂ→ℝ) ((s:ℂ)*(orderedEigenvalues A j-z)))) ∂μ := by
  have hL : Continuous (fun p : PlanarVagueMeasure ↦ (laplace p f:ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
  change (∫ p,(laplace p f:ℝ) ∂μ.map (scaledBandWindowConfiguration s z B))=_
  rw [integral_map (measurable_scaledBandWindowConfiguration s z hB).aemeasurable hL.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun A ↦ laplace_scaledBandWindowConfiguration s z hB A f)

theorem integral_windowLaw_laplace_eq_unitIndicator {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (f : PlanarLaplaceTest) :
    (∫ p,(laplace p f:ℝ) ∂windowLaw B hBb)=unitPlanarPoissonLaplace (B.indicator (f.val:ℂ→ℝ)) := by
  let : IsFiniteMeasure ((volume:Measure ℂ).restrict B) :=
    isFiniteMeasure_restrict.mpr (boundedWindow_volume_lt_top hBb).ne
  change (∫ p,(laplace p f:ℝ) ∂law (volume.restrict B))=_
  rw [integral_law_laplace,unitPlanarPoissonLaplace]
  have hInd : (fun z ↦ 1-Real.exp (-B.indicator (f.val:ℂ→ℝ) z))=
      B.indicator (fun z ↦ 1-Real.exp (-f.val z)) := by
    funext z
    by_cases hz : z∈B <;> simp [hz]
  rw [hInd,integral_indicator hB]

theorem windowLaw_innerRegular (B : Set ℂ) (hBb : Bornology.IsBounded B) :
    (windowLaw B hBb:Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen := by
  let : IsFiniteMeasure ((volume:Measure ℂ).restrict B) :=
    isFiniteMeasure_restrict.mpr (boundedWindow_volume_lt_top hBb).ne
  exact law_innerRegular (volume.restrict B)

theorem tendstoUniformlyOn_windowConfigurationLaw_laplace_of_counts_and_mean
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)]
    {ν : ℕ→ℂ→ℝ} (hCounts : BulkPoissonBorelWindowCountVariationLimit M ν)
    (hMean : UnfoldedWindowMeanLimit M ν)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (f : PlanarLaplaceTest) :
    TendstoUniformlyOn (fun n z ↦
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)
      ∫ p,(laplace p f:ℝ) ∂scaledBandWindowConfigurationLaw (M (W n) (L n)) s z hB)
      (fun _ ↦ ∫ p,(laplace p f:ℝ) ∂windowLaw B hBb) atTop (bulk δ) := by
  obtain ⟨R,hR,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  let g := B.indicator (f.val:ℂ→ℝ)
  have hfM : Measurable (f.val:ℂ→ℝ) := f.val.continuous.measurable
  have hg : Measurable g := hfM.indicator hB
  have hg₀ (z : ℂ) : 0≤g z := indicator_nonneg (fun w _ ↦ f.property w) z
  have hOut (z : ℂ) (hz : z∉closedBall (0:ℂ) R) : g z=0 :=
    Set.indicator_of_notMem (fun hb ↦ hz (ball_subset_closedBall (hBR hb))) _
  have hBound : BddAbove (g '' closedBall (0:ℂ) R) := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) R).bddAbove_image f.val.continuous.continuousOn
    refine ⟨C,?_⟩
    rintro y ⟨z,hz,rfl⟩
    have hUpper : f.val z≤C := hC (mem_image_of_mem _ hz)
    by_cases h : z∈B
    · rw [show g z=f.val z from Set.indicator_of_mem h _]
      exact hUpper
    · rw [show g z=0 from Set.indicator_of_notMem h _]
      exact (f.property z).trans hUpper
  simp_rw [integral_scaledBandWindowConfigurationLaw_laplace,integral_windowLaw_laplace_eq_unitIndicator hB hBb]
  exact tendstoUniformlyOn_unfoldedBorelLaplace_of_counts_and_mean M hCounts hMean hδ hδ' W L hW hL
    hN hScale hg hg₀ hR.le hOut hBound

def BulkBorelWindowPointProcessLimit
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)] (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ B : Set ℂ,∀ hB : MeasurableSet B,∀ hBb : Bornology.IsBounded B,∀ z : ℕ→ℂ,
      (∀ n,z n∈bulk δ) →
      Tendsto (fun n ↦
        let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
        scaledBandWindowConfigurationLaw (M (W n) (L n)) s (z n) hB)
        atTop (𝓝 (windowLaw B hBb))

theorem bulkBorelWindowPointProcessLimit_of_counts_and_mean
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)]
    {ν : ℕ→ℂ→ℝ} (hCounts : BulkPoissonBorelWindowCountVariationLimit M ν)
    (hMean : UnfoldedWindowMeanLimit M ν) :
    BulkBorelWindowPointProcessLimit M ν := by
  intro δ hδ hδ' W L hW hL hN hScale B hB hBb z hz
  apply tendsto_of_laplace (windowLaw_innerRegular B hBb)
  intro f
  have h := tendstoUniformlyOn_windowConfigurationLaw_laplace_of_counts_and_mean M hCounts hMean
    hδ hδ' W L hW hL hN hScale hB hBb f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn
  rw [dist_comm]
  exact hn (z n) (hz n)

end NHBandPoisson
