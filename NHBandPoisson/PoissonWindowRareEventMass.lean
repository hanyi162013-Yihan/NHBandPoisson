module

public import NHBandPoisson.RareEventCountMass
public import NHBandPoisson.PoissonCountMean
public import NHBandPoisson.ProportionalPoissonAllocation
public import NHBandPoisson.PoissonUnfoldedRingWindowMean

/-! In the Poisson regime, the expected number of eigenvalues in a
bounded Borel window on a vanishing-probability event tends to zero. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Function
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

theorem tendstoUniformly_scaledBandWindowCount_of_borel_variation
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) (ν : ℕ → ℂ → ℝ)
    (hCounts : BulkPoissonBorelWindowCountVariationLimit μ ν)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
    TendstoUniformly (fun n S ↦ ((μ (W n) (L n)).map (scaledBandWindowCount (s n) (z n) B)).real S)
      (fun S ↦ (poissonMeasure (volume B).toNNReal).real S) atTop := by
  intro s
  let U (_ : Fin 1) := B
  let E (v : Fin 1 → ℕ) := v 0
  have hU : ∀ i,MeasurableSet (U i) := fun _ ↦ hB
  have hE : Measurable E := measurable_pi_apply 0
  have hModel : (PlanarPoissonSample.borelWindowCountVectorLaw U).map E=poissonMeasure (volume B).toNNReal := by
    rw [← map_unitPlanarPoissonLaw_planarVagueWindowCountVector U hU,
      Measure.map_map hE (measurable_planarVagueWindowCountVector U hU)]
    exact map_unitPlanarPoissonLaw_planarVagueWindowCount hB hBb
  have hSrc n : (scaledBandWindowCountVectorLaw (μ (W n) (L n)) (s n) (z n) U).map E=
      (μ (W n) (L n)).map (scaledBandWindowCount (s n) (z n) B) := by
    unfold scaledBandWindowCountVectorLaw
    rw [Measure.map_map hE (measurable_scaledBandWindowCountVector (s n) (z n) hU)]
    rfl
  have h := hCounts δ hδ hδ' W L hW hL hN hScale 1 U hU (fun _ ↦ hBb)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn S
  have hS := hn (z n,E ⁻¹' S) ⟨hz n,mem_univ _⟩
  have hMeas : MeasurableSet S := MeasurableSet.of_discrete
  rw [← hSrc n,← hModel,measureReal_def,measureReal_def,Measure.map_apply hE hMeas,Measure.map_apply hE hMeas,
    ← measureReal_def,← measureReal_def]
  exact hS

theorem tendsto_integral_scaledBandWindowCount_of_mean_limit
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) (ν : ℕ → ℂ → ℝ)
    (hMean : UnfoldedWindowMeanLimit μ ν)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
    Tendsto (fun n ↦ ∫ A,(scaledBandWindowCount (s n) (z n) B A:ℝ) ∂μ (W n) (L n)) atTop
      (𝓝 (volume.real B)) := by
  intro s
  obtain ⟨R,hR,hRB⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hMean δ hδ hδ' W L hW hL hN hScale R ε hR.le hε] with n hn
  rw [Real.dist_eq]
  exact hn (z n) (hz n) B hB (hRB.trans ball_subset_closedBall)

theorem tendsto_setIntegral_scaledBandWindowCount_of_rare_events
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (μ W L)]
    (ν : ℕ → ℂ → ℝ) (hCounts : BulkPoissonBorelWindowCountVariationLimit μ ν) (hMean : UnfoldedWindowMeanLimit μ ν)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (D : ∀ n,Set (BandMatrix (W n) (L n)))
    (hD : Tendsto (fun n ↦ (μ (W n) (L n)).real (D n)) atTop (𝓝 0)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
    Tendsto (fun n ↦ ∫ A in D n,(scaledBandWindowCount (s n) (z n) B A:ℝ) ∂μ (W n) (L n)) atTop
      (𝓝 0) := by
  intro s
  have hTV := tendstoUniformly_scaledBandWindowCount_of_borel_variation μ ν hCounts
    hδ hδ' W L hW hL hN hScale z hz hB hBb
  have hExp := tendsto_integral_scaledBandWindowCount_of_mean_limit μ ν hMean
    hδ hδ' W L hW hL hN hScale z hz hB hBb
  let a := (volume B).toNNReal
  apply tendsto_setIntegral_count_of_rare_events (fun n ↦ μ (W n) (L n))
    (fun n ↦ scaledBandWindowCount (s n) (z n) B)
    (fun n ↦ measurable_scaledBandWindowCount _ _ hB)
    (fun n ↦ integrable_scaledBandWindowCount_real _ _ _ hB)
    (poissonMeasure a) (integrable_poissonCount a) hTV _ D hD
  rw [integral_poissonCount]
  exact hExp

end NHBandPoisson
