module

public import PoissonThreeColumns
public import NHBandPoisson.PoissonDirectionRing
public import NHBandPoisson.PoissonCountWasserstein
public import NHBandPoisson.RevisedOpenComparison
public import NHBandPoisson.RevisedRingDensityRate

/-! Theorems 1.2 and 1.3 of BandColumn_expanded, and the infinite-time
Poisson limit in Theorem 1.8(c). The analytic estimates are discharged
before any assumptions on the width sequence or the centers are used. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

theorem expanded_theorem1_2 : ExpandedTheorem1_2 :=
  ⟨expanded_density_qualitative.1,expanded_density_qualitative.2,expandedBulkDensityRate⟩

theorem poisson_column_estimates : PoissonColumnEstimates :=
  poisson_estimates_of_three_columns RevisedRing.ringColumnComparison
    RevisedOpen.openColumnComparison poisson_near_column_decay

theorem poisson_near_disk_comparison : PoissonNearDiskComparison :=
  poisson_column_disk_comparison poisson_column_estimates

theorem poisson_full_range_laplace : PoissonFullRangeLaplace :=
  poisson_column_laplace poisson_column_estimates

/-- Both normalizations of the point process in Theorem 1.3. -/
theorem poisson_full_range
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) :
    Tendsto (fun n ↦ ringSpectralPointProcessLaw bulkMeanDensityLimit (W n) (L n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw
      (matrixLaw (W n) (L n)) (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n))
        atTop (𝓝 piInversePlanarPoissonLaw)) :=
  poisson_column_processes poisson_column_estimates hδ hδ' hW hL h z hz

variable {I : Type} [Fintype I]
local notation "V" => I → ℕ

/-- Both count-vector conclusions in Theorem 1.3 for bounded continuity
sets. The transport cost is the ℓ¹ distance between count vectors. -/
theorem poisson_count_couplings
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
  poisson_column_count_couplings poisson_column_estimates
    hδ hδ' hW hL h hz hB hb hNull hDis hε


theorem poisson_count_wasserstein
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {z : ℕ→ℂ} (hz : ∀ n,z n∈bulk δ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0) :
    Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (poissonCutScale W L z n) (z n) B)
      (Measure.pi (fun i ↦ poissonMeasure (volume (B i)).toNNReal))) atTop (𝓝 0) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n) B)
      (Measure.pi (fun i ↦ poissonMeasure ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal))))
        atTop (𝓝 0)) := by
  have hΓ := fun {ε : ℝ} (he : 0<ε) ↦
    poisson_count_couplings hδ hδ' hW hL h hz hB hb hNull hDis he
  exact ⟨countWassersteinOne_tendsto fun _ he ↦ (hΓ he).1,
    fun hg ↦ countWassersteinOne_tendsto fun _ he ↦ (hΓ he).2 hg⟩

/-- Theorem 1.3. The Laplace functional is uniform on the whole bulk.
Centers may move, the bandwidth may oscillate or stay bounded, and
count convergence holds for all bounded continuity sets disjoint up
to area zero. -/
theorem expanded_theorem1_3
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    (∀ f : ℂ→ℝ, Continuous f → HasCompactSupport f → (∀ w,0≤f w) →
      TendstoUniformlyOn (fun n z ↦ ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) z f)
        (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ)) ∧
    ∀ z : ℕ→ℂ, (∀ n,z n∈bulk δ) →
    (Tendsto (fun n ↦ ringSpectralPointProcessLaw bulkMeanDensityLimit (W n) (L n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw
      (matrixLaw (W n) (L n)) (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n))
        atTop (𝓝 piInversePlanarPoissonLaw))) ∧
    ∀ {I : Type} [Fintype I], ∀ B : I → Set ℂ, (∀ i,MeasurableSet (B i)) →
    (∀ i,Bornology.IsBounded (B i)) → (∀ i,volume (frontier (B i))=0) →
    (∀ i j,i≠j → volume (B i ∩ B j)=0) →
    Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (poissonCutScale W L z n) (z n) B)
      (Measure.pi (fun i ↦ poissonMeasure (volume (B i)).toNNReal))) atTop (𝓝 0) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n) B)
      (Measure.pi (fun i ↦ poissonMeasure ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal))))
        atTop (𝓝 0)) := by
  refine ⟨poisson_full_range_laplace δ hδ hδ' W L hW hL h,fun z hz ↦
    ⟨poisson_full_range hδ hδ' hW hL h z hz,?_⟩⟩
  intro J _ B hB hb hNull hDis
  exact poisson_count_wasserstein hδ hδ' hW hL h hz hB hb hNull hDis

/-- Infinite-time Poisson endpoint, including the count transport limit. -/
theorem expanded_theorem1_8c (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n) (ht : Tendsto τ atTop atTop) :
    Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) ∧
    ∀ {I : Type} [Fintype I], ∀ B : I → Set ℂ, ∀ hB : ∀ i, MeasurableSet (B i),
      (∀ i,Bornology.IsBounded (B i)) → (∀ i,volume (frontier (B i))=0) →
      (∀ i j,i≠j → volume (B i ∩ B j)=0) →
      Tendsto (fun n ↦ countWassersteinOne
        (crossoverCountReadoutLaw (crossoverCenterPointProcessLaw (hτ n)) B hB : Measure (I → ℕ))
        (Measure.pi (fun i ↦ poissonMeasure ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal))))
          atTop (𝓝 0) := by
  refine ⟨poisson_column_crossover_endpoint poisson_column_estimates τ hτ ht,?_⟩
  intro J _ B hB hb hNull hDis
  exact countWassersteinOne_tendsto fun _ hε ↦
    poisson_column_crossover_count_coupling poisson_column_estimates τ hτ ht hB hb hNull hDis hε

end NHBandPoisson

