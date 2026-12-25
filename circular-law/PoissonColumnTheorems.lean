module

public import PoissonExpandedCounts
public import NHBandPoisson.PoissonNearRetention

/-! Theorems 1.3 and 1.8(c) of BandColumn_expanded, conditional on the
analytic estimates listed below. The coupling, cut construction, and
disk comparison are deductions from these estimates. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

/-- Analytic inputs for the new regime. The earlier regime and the
positive lower bound on the infinite-volume density are already proved. -/
structure PoissonColumnEstimates : Prop where
  ring : PoissonColumnOnePoint finiteRingDensity
  path : PoissonColumnOnePoint finiteOpenDensity
  multiple : ∀ δ : ℝ,0<δ → δ<1 → OpenNearMultipleHit δ
  decay : PoissonNearColumnDecay
  marks : PoissonNearBadMarks

theorem poisson_column_disk_comparison (H : PoissonColumnEstimates) :
    PoissonNearDiskComparison :=
  poissonNearDiskComparison_of_column_estimates
    (fun _ hδ hδ' ↦ exists_bulkMeanDensityLimit_lower hδ hδ')
    growingWidthBulkDensityRate H.ring H.path H.multiple H.decay H.marks

theorem poisson_column_laplace (H : PoissonColumnEstimates) : PoissonFullRangeLaplace :=
  poisson_expanded_laplace_of_path_estimates (poissonNearOnePoint_of_column H.ring)
    H.multiple (poisson_column_disk_comparison H)

/-- The process limits in Theorem 1.3, including oscillating widths. -/
theorem poisson_column_processes (H : PoissonColumnEstimates)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) :
    Tendsto (fun n ↦ ringSpectralPointProcessLaw bulkMeanDensityLimit (W n) (L n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw
      (matrixLaw (W n) (L n)) (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n))
        atTop (𝓝 piInversePlanarPoissonLaw)) :=
  ⟨tendsto_unfoldedPoisson_fullRange (poisson_column_laplace H) hδ hδ' hW hL hz h,
    fun hg ↦ tendsto_sqrtSizePoisson_fullRange (poisson_column_laplace H)
      growingWidthBulkDensityRate hδ hδ' hW hL hz hg h⟩

variable {I : Type} [Fintype I]
local notation "V" => I → ℕ

/-- Both count-vector conclusions in Theorem 1.3 for bounded continuity
sets. The transport cost is the ℓ¹ distance between count vectors. -/
theorem poisson_column_count_couplings (H : PoissonColumnEstimates)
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
      (∫⁻ v,crossoverCountTransportCost v ∂Γ)<ENNReal.ofReal ε) := by
  have hOne := poissonNearOnePoint_of_column H.ring
  have hCompare := poisson_column_disk_comparison H
  exact ⟨poisson_expanded_counts_of_path_estimates hOne H.multiple hCompare hδ hδ' hW hL h
      hz hB hb hNull hDis hε,
    fun hg ↦ poisson_expanded_sqrtSize_counts_of_path_estimates hOne H.multiple hCompare
      hδ hδ' hW hL h hg hz hB hb hNull hDis hε⟩

/-- The infinite-time limit in Theorem 1.8(c). -/
theorem poisson_column_crossover_endpoint (H : PoissonColumnEstimates)
    (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n) (ht : Tendsto τ atTop atTop) :
    Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  tendsto_crossoverCenterPointProcessLaw_poisson_of_fullRange
    (poisson_column_laplace H) growingWidthBulkDensityRate τ hτ ht

theorem poisson_column_crossover_count_coupling (H : PoissonColumnEstimates)
    (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n) (ht : Tendsto τ atTop atTop)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∃ Γ : Measure (V×V),
      Γ.map Prod.fst=(crossoverCountReadoutLaw (crossoverCenterPointProcessLaw (hτ n)) B hB:Measure V) ∧
      Γ.map Prod.snd=Measure.pi (fun i ↦ poissonMeasure ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal)) ∧
      (∫⁻ v,crossoverCountTransportCost v ∂Γ)<ENNReal.ofReal ε :=
  crossover_poisson_count_endpoint_of_vague τ hτ
    (poisson_column_crossover_endpoint H τ hτ ht) hB hb hNull hDis hε

end NHBandPoisson
