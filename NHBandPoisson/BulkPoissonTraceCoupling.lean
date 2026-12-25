module

public import NHBandPoisson.PoissonTraceCoupledSpectra

/-! Joint bulk limits of the original and trace-centered spectra under
the same matrices, including the standardized trace. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

def BulkPoissonTraceCoupledSpectrumLimit (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → (∀ n, z n ∈ bulk δ) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ r : ℝ, Tendsto (fun n ↦ unfoldedTraceScale ν (W n) (L n) (z n)) atTop (𝓝 r) →
    Tendsto (fun n ↦ traceCoupledSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n)) atTop
      (𝓝 (poissonTraceCoupledLimitLaw r)) ∧
    Tendsto (fun n ↦ traceCoupledSpectralPointProcessLaw (openMatrixLaw (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n)) atTop
      (𝓝 (poissonTraceCoupledLimitLaw r))

theorem bulkPoissonTraceCoupledSpectrumLimit_of_traceIndependence
    {ν : ℕ → ℂ → ℝ} (h : BulkPoissonTraceIndependence ν) :
    BulkPoissonTraceCoupledSpectrumLimit ν := by
  intro δ hδ hδ' W L z hW hL hz hN hScale r hR
  let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
  obtain ⟨hRing,hOpen⟩ := h δ hδ hδ' W L z hW hL hz hN hScale
  exact ⟨tendsto_traceCoupledSpectralPointProcessLaw W L (fun n ↦ matrixLaw (W n) (L n)) s z hR hRing,
    tendsto_traceCoupledSpectralPointProcessLaw W L (fun n ↦ openMatrixLaw (W n) (L n)) s z hR hOpen⟩

theorem bulkPoissonTraceCoupledSpectrumLimit_of_theorem1_4 (h : Theorem1_4) :
    ∃ ν, IsBulkMeanDensity ν ∧ BulkPoissonTraceCoupledSpectrumLimit ν := by
  obtain ⟨ν,hν,hP⟩ := bulkPoissonTraceIndependence_of_theorem1_4 h
  exact ⟨ν,hν,bulkPoissonTraceCoupledSpectrumLimit_of_traceIndependence hP⟩

theorem poissonTraceCoupledLimitLaw_zero :
    poissonTraceCoupledLimitLaw 0 =
      ((circularGaussianProbability 1).prod unitPlanarPoissonLaw).map (fun p ↦ (p.1,p.2,p.2)) := by
  rw [poissonTraceCoupledLimitLaw]
  congr 1
  funext p
  simp [traceCenteredSpectrumReadout]

theorem ae_equal_spectra_poissonTraceCoupledLimitLaw_zero :
    ∀ᵐ p ∂(poissonTraceCoupledLimitLaw 0 : Measure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure)),
      p.2.1 = p.2.2 := by
  rw [poissonTraceCoupledLimitLaw_zero]
  have hF : Continuous (fun p : ℂ × PlanarVagueMeasure ↦ (p.1,p.2,p.2)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)
  change ∀ᵐ p ∂((circularGaussian 1).prod (unitPlanarPoissonLaw : Measure PlanarVagueMeasure)).map
    (fun p ↦ (p.1,p.2,p.2)), p.2.1 = p.2.2
  have hS : MeasurableSet {p : ℂ × PlanarVagueMeasure × PlanarVagueMeasure | p.2.1 = p.2.2} :=
    (isClosed_eq continuous_snd.fst continuous_snd.snd).measurableSet
  rw [ae_map_iff hF.measurable.aemeasurable hS]
  exact ae_of_all _ fun _ ↦ rfl

end NHBandPoisson

