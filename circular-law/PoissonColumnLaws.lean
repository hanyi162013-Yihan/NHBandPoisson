module

public import PoissonThreeColumns
public import NHBandPoisson.RevisedRingReduction
public import NHBandPoisson.RevisedOpenReduction
public import NHBandPoisson.PoissonDirectionEstimate

/-! Current reductions for the revised paper, keeping the finite-dimensional
law and regularity assumptions visible at the process and count endpoints. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

theorem poisson_estimates_of_column_laws
    (hr : RevisedRing.RingColumnTableLaw) (ho : RevisedOpen.OpenColumnTableLaw)
    (hp : DirectionProjectiveLaws) (he : DirectionRegularity) (hi : RevisedCoreIntervalEstimate) :
    PoissonColumnEstimates :=
  poisson_estimates_of_three_columns (RevisedRing.ringColumnComparison_of_tableLaw hr)
    (RevisedOpen.openActiveColumnComparison ho)
    (poisson_coupled_column_of_local (revisedCoreDirection_of_projective hp he) hi)

theorem expanded_density_poisson_and_crossover_of_column_laws
    (hr : RevisedRing.RingColumnTableLaw) (ho : RevisedOpen.OpenColumnTableLaw)
    (hp : DirectionProjectiveLaws) (he : DirectionRegularity) (hi : RevisedCoreIntervalEstimate) :
    ExpandedTheorem1_2 ∧ PoissonFullRangeLaplace ∧
    ∀ τ : ℕ → ℝ, ∀ hτ : ∀ n, 0 < τ n, Tendsto τ atTop atTop →
      Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  expanded_density_poisson_and_crossover_of_three_columns
    (RevisedRing.ringColumnComparison_of_tableLaw hr) (RevisedOpen.openActiveColumnComparison ho)
    (poisson_coupled_column_of_local (revisedCoreDirection_of_projective hp he) hi)

theorem poisson_full_range_of_column_laws
    (hr : RevisedRing.RingColumnTableLaw) (ho : RevisedOpen.OpenColumnTableLaw)
    (hp : DirectionProjectiveLaws) (he : DirectionRegularity) (hi : RevisedCoreIntervalEstimate)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) :
    Tendsto (fun n ↦ ringSpectralPointProcessLaw bulkMeanDensityLimit (W n) (L n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw
      (matrixLaw (W n) (L n)) (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n))
        atTop (𝓝 piInversePlanarPoissonLaw)) :=
  poisson_column_processes (poisson_estimates_of_column_laws hr ho hp he hi) hδ hδ' hW hL h z hz

variable {I : Type} [Fintype I]
local notation "V" => I → ℕ

/-- Both count-vector conclusions in Theorem 1.3 for bounded continuity
sets. The transport cost is the ℓ¹ distance between count vectors. -/
theorem poisson_count_couplings_of_column_laws
    (hr : RevisedRing.RingColumnTableLaw) (ho : RevisedOpen.OpenColumnTableLaw)
    (hp : DirectionProjectiveLaws) (he : DirectionRegularity) (hi : RevisedCoreIntervalEstimate)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {z : ℕ→ℂ} (hz : ∀ n,z n∈bulk δ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0)
    {ε : ℝ} (hε : 0<ε) :
    (∀ᶠ n in atTop,∃ Γ : Measure (V×V),
      Γ.map Prod.fst=scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (poissonCutScale W L z n) (z n) B ∧
      Γ.map Prod.snd=Measure.pi (fun i ↦ poissonMeasure (volume (B i)).toNNReal) ∧
      (∫⁻ v,crossoverCountTransportCost v ∂Γ)<ENNReal.ofReal ε) ∧
    (Tendsto W atTop atTop → ∀ᶠ n in atTop,∃ Γ : Measure (V×V),
      Γ.map Prod.fst=scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n) B ∧
      Γ.map Prod.snd=Measure.pi (fun i ↦ poissonMeasure ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal)) ∧
      (∫⁻ v,crossoverCountTransportCost v ∂Γ)<ENNReal.ofReal ε) :=
  poisson_column_count_couplings (poisson_estimates_of_column_laws hr ho hp he hi)
    hδ hδ' hW hL h hz hB hb hNull hDis hε

end NHBandPoisson
