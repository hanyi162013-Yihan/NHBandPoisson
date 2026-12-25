module

public import PoissonWithCircularLower
public import NHBandPoisson.PoissonNearLaplace
public import NHBandPoisson.CrossoverPoissonFullRangeDiagonal

/-! The expanded Poisson and crossover conclusions with the outstanding
estimates isolated. The v64 statements and proofs remain available. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

/-- The part of the new range outside (6.3) is unconditional. -/
theorem poisson_expanded_far {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    {W L : ℕ→ℕ} (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hFar : ∀ n,((W n*L n:ℕ):ℝ)^(1/8:ℝ)<poissonAspectRoot (W n) (L n))
    {f : ℂ→ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (h₀ : ∀ z,0≤f z) :
    TendstoUniformlyOn (fun n z ↦ ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) z f)
      (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ) := by
  obtain ⟨ν,hν,hOld⟩ := theorem1_4
  have hl (n : ℕ) : 1≤L n := (by decide : 1≤4).trans (hL n)
  have hs := tendsto_oldPoissonScale_of_far hW hl hN fun n h ↦
    (not_le_of_gt (hFar n)) ((poissonAspectRoot_near_iff (hW n) (hl n)).mp h)
  have h := (hOld δ hδ hδ').2 W L hW hL hN hs f hf hc h₀
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn z hz
  have he := tendsto_nhds_unique ((hν _ (hW n) δ hδ hδ').tendsto_at hz)
    ((isBulkMeanDensity_bulkMeanDensityLimit _ (hW n) δ hδ hδ').tendsto_at hz)
  simpa only [ringSpectralLaplace,he] using hn z hz

theorem poisson_expanded_laplace_of_path_estimates
    (hOne : PoissonNearOnePoint)
    (hMultiple : ∀ δ : ℝ,0<δ → δ<1 → OpenNearMultipleHit δ)
    (hCompare : PoissonNearDiskComparison) : PoissonFullRangeLaplace :=
  poissonFullRangeLaplace_of_near theorem1_4
    (poissonNearCriticalLaplace_of_path_estimates
      (fun _ hδ hδ' ↦ exists_bulkMeanDensityLimit_lower hδ hδ')
      growingWidthBulkDensityRate hOne hMultiple hCompare)

/-- The Laplace and vague-law clauses of Theorem 1.3 for W=o(√N). -/
theorem poisson_expanded_processes_of_path_estimates
    (hOne : PoissonNearOnePoint)
    (hMultiple : ∀ δ : ℝ,0<δ → δ<1 → OpenNearMultipleHit δ)
    (hCompare : PoissonNearDiskComparison)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    (∀ f : ℂ→ℝ, Continuous f → HasCompactSupport f → (∀ w,0≤f w) →
      TendstoUniformlyOn (fun n z ↦ ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) z f)
        (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ)) ∧
    ∀ z : ℕ→ℂ,(∀ n,z n∈bulk δ) →
      Tendsto (fun n ↦ ringSpectralPointProcessLaw bulkMeanDensityLimit (W n) (L n) (z n))
        atTop (𝓝 unitPlanarPoissonLaw) ∧
      (Tendsto W atTop atTop → Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw
        (matrixLaw (W n) (L n)) (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n))
          atTop (𝓝 piInversePlanarPoissonLaw)) := by
  have hLap := poisson_expanded_laplace_of_path_estimates hOne hMultiple hCompare
  exact ⟨hLap δ hδ hδ' W L hW hL h,fun z hz ↦
    ⟨tendsto_unfoldedPoisson_fullRange hLap hδ hδ' hW hL hz h,fun hg ↦
      tendsto_sqrtSizePoisson_fullRange hLap growingWidthBulkDensityRate hδ hδ' hW hL hz hg h⟩⟩

/-- The vague-law clause of Theorem 1.8(c), via the diagonal in Corollary 16.2. -/
theorem crossover_poisson_endpoint_of_path_estimates
    (hOne : PoissonNearOnePoint)
    (hMultiple : ∀ δ : ℝ,0<δ → δ<1 → OpenNearMultipleHit δ)
    (hCompare : PoissonNearDiskComparison)
    (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n) (ht : Tendsto τ atTop atTop) :
    Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  tendsto_crossoverCenterPointProcessLaw_poisson_of_fullRange
    (poisson_expanded_laplace_of_path_estimates hOne hMultiple hCompare)
    growingWidthBulkDensityRate τ hτ ht

end NHBandPoisson
