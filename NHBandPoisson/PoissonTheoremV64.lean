module

public import NHBandPoisson.GrowingDensityFromDiskExpansion
public import NHBandPoisson.OpenChainPoissonLimit

/-! The revised Part II statement adds the growing-width density estimate
and its square-root-scale Poisson corollary for the ring and the path. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

def BulkSqrtSizePoissonLimit
    (μ : ∀ W L : ℕ, Measure (BandMatrix W L)) [∀ W L, IsProbabilityMeasure (μ W L)] : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ (W L : ℕ→ℕ) (z : ℕ→ℂ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → (∀ n,z n∈bulk δ) →
    Tendsto W atTop atTop → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ (W n) (L n))
      (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n)) atTop (𝓝 piInversePlanarPoissonLaw)

def Theorem1_4_v64 : Prop :=
  Theorem1_4 ∧ GrowingWidthBulkDensityRate bulkMeanDensityLimit ∧
    BulkSqrtSizePoissonLimit matrixLaw ∧ BulkSqrtSizePoissonLimit openMatrixLaw

theorem growingWidthBulkDensityRate_of_isBulkMeanDensity {ν : ℕ→ℂ→ℝ}
    (h : GrowingWidthBulkDensityRate bulkMeanDensityLimit) (hν : IsBulkMeanDensity ν) :
    GrowingWidthBulkDensityRate ν := by
  intro δ hδ hδ'
  obtain ⟨C,hC,hRate⟩ := h δ hδ hδ'
  refine ⟨C,hC,?_⟩
  filter_upwards [hRate,eventually_ge_atTop 1] with W hW hw
  intro z hz
  have hEq := tendsto_nhds_unique ((hν W hw δ hδ hδ').tendsto_at hz)
    ((isBulkMeanDensity_bulkMeanDensityLimit W hw δ hδ hδ').tendsto_at hz)
  rw [hEq]
  exact hW z hz

theorem theorem1_4_v64_of_densityRate (hBase : Theorem1_4)
    (hDensity : GrowingWidthBulkDensityRate bulkMeanDensityLimit) : Theorem1_4_v64 := by
  obtain ⟨ν,hν,hRing⟩ := theorem1_4_pointProcess_of_laplace hBase
  obtain ⟨ν',hν',hOpen⟩ := openChainPoissonLimit_of_theorem1_4 hBase
  refine ⟨hBase,hDensity,?_,?_⟩
  · intro δ hδ hδ' W L z hW hL hz hGrow hN hScale
    exact tendsto_ringPoisson_sqrtSize_of_growingWidthRate
      (growingWidthBulkDensityRate_of_isBulkMeanDensity hDensity hν) hRing
      hδ hδ' W L z hW hL hz hGrow hN hScale
  · intro δ hδ hδ' W L z hW hL hz hGrow hN hScale
    have hOwn := (hOpen δ hδ hδ' W L hW hL hN hScale).2 z hz
    have hRate := growingWidthBulkDensityRate_of_isBulkMeanDensity hDensity hν'
    exact tendsto_sqrtSizeSpectrum_of_density_limit (fun n ↦ openMatrixLaw (W n) (L n))
      (fun n ↦ ν' (W n) (z n)) z (tendsto_bulkDensity_of_growingWidthRate hRate hδ hδ' hGrow hz) hOwn

theorem theorem1_4_v64_of_diskExpansion (hBase : Theorem1_4)
    (hExpansion : GrowingWidthRingDiskExpansion) : Theorem1_4_v64 :=
  theorem1_4_v64_of_densityRate hBase (growingWidthBulkDensityRate_of_ringDiskExpansion hExpansion)

end NHBandPoisson
