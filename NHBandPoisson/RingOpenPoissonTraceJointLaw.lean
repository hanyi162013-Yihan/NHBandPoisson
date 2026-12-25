module

public import NHBandPoisson.PoissonTraceCoupledMarginals
public import NHBandPoisson.RingOpenPoissonJointVagueLimit
public import NHBandPoisson.JointObservationApproximation
public import NHBandPoisson.DiscreteObservationMismatch

/-! The original periodic and open views of the same matrix have a
common Poisson limit jointly with their shared standardized trace. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace NHBandPoisson

def scaledSpectralConfiguration {W L : ℕ} (s : ℝ) (z : ℂ) (A : BandMatrix W L) :
    PlanarVagueMeasure :=
  PlanarVagueMeasure.ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))

theorem measurable_scaledSpectralConfiguration {W L : ℕ} (s : ℝ) (z : ℂ) :
    Measurable (scaledSpectralConfiguration (W := W) (L := L) s z) :=
  PlanarVagueMeasure.continuous_ofFinite.measurable.comp
    (measurable_pi_iff.mpr fun j ↦
      (measurable_orderedEigenvalues.eval (a := j)).sub_const z |>.const_mul (s:ℂ))

def ringOpenTraceSpectralLaw (W L : ℕ) (s : ℝ) (z : ℂ) :
    ProbabilityMeasure ((ℂ × PlanarVagueMeasure) × PlanarVagueMeasure) :=
  ⟨(matrixLaw W L).map (fun A ↦
    ((standardizedMatrixTrace A,scaledSpectralConfiguration s z A),
      scaledSpectralConfiguration s z (cutPeriodicWrap A))),inferInstance⟩

def ringOpenTracePoissonLaw :
    ProbabilityMeasure ((ℂ × PlanarVagueMeasure) × PlanarVagueMeasure) :=
  ((circularGaussianProbability 1).prod unitPlanarPoissonLaw).map (fun p ↦ (p,p.2))

set_option maxHeartbeats 6400000 in
theorem tendsto_ringOpenTraceSpectralLaw_of_jointVague
    (hPair : BulkRingOpenPoissonJointVagueLimit)
    {ν : ℕ → ℂ → ℝ} (hν : IsBulkMeanDensity ν) (hTrace : BulkPoissonTraceIndependence ν)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (z : ℕ → ℂ)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ringOpenTraceSpectralLaw (W n) (L n)
      (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n))
      atTop (𝓝 ringOpenTracePoissonLaw) := by
  let _ : PseudoMetricSpace PlanarVagueMeasure := pseudoMetrizableSpacePseudoMetric _
  let Ω := (PlanarPoissonSample.State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  obtain ⟨P,_,hMarg,_,_,hVague⟩ := hPair δ hδ hδ' W L hW hL hN hScale z hz
  let E (n : ℕ) (p : Ω) := p.2 n
  have hE (n : ℕ) : Measurable (E n) := (measurable_pi_apply n).comp measurable_snd
  let _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hE 0).aemeasurable).mp ((hMarg 0).symm ▸ inferInstance)
  let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let C (n : ℕ) := scaledSpectralConfiguration (W := W n) (L := L n) (s n) (z n)
  let F (n : ℕ) (p : Ω) := C n (E n p)
  let G (n : ℕ) (p : Ω) := C n (cutPeriodicWrap (E n p))
  let Z (n : ℕ) (p : Ω) := (standardizedMatrixTrace (E n p),F n p)
  have hC (n : ℕ) : Measurable (C n) := measurable_scaledSpectralConfiguration _ _
  have hF (n : ℕ) : Measurable (F n) := (hC n).comp (hE n)
  have hG (n : ℕ) : Measurable (G n) := (hC n).comp
    ((continuous_cutPeriodicWrap (W n) (L n)).measurable.comp (hE n))
  have hZ (n : ℕ) : Measurable (Z n) :=
    ((continuous_standardizedMatrixTrace _ _).measurable.comp (hE n)).prodMk (hF n)
  have hDen (n : ℕ) : ν (W n) (z n) = bulkMeanDensityLimit (W n) (z n) :=
    tendsto_nhds_unique ((hν _ (hW n) _ hδ hδ').tendsto_at (hz n))
      ((isBulkMeanDensity_bulkMeanDensityLimit _ (hW n) _ hδ hδ').tendsto_at (hz n))
  have hZWeak : Tendsto (fun n ↦ observationLaw P (hZ n)) atTop
      (𝓝 ((circularGaussianProbability 1).prod unitPlanarPoissonLaw)) := by
    refine ((hTrace δ hδ hδ' W L z hW hL hz hN hScale).1).congr fun n ↦ ?_
    rw [hDen n]
    apply ProbabilityMeasure.toMeasure_injective
    let M (A : BandMatrix (W n) (L n)) := (standardizedMatrixTrace A,C n A)
    have hM : Measurable M := (continuous_standardizedMatrixTrace _ _).measurable.prodMk (hC n)
    change (matrixLaw (W n) (L n)).map M = P.map (M ∘ E n)
    rw [← Measure.map_map hM (hE n),hMarg n]
  let J (p : ℂ × PlanarVagueMeasure) := (p,p.2)
  have hJ : Continuous J := continuous_id.prodMk continuous_snd
  have hWeak : Tendsto (fun n ↦ observationLaw P ((hZ n).prodMk (hF n))) atTop
      (𝓝 ringOpenTracePoissonLaw) := by
    have h := ((ProbabilityMeasure.continuous_map hJ).tendsto _).comp hZWeak
    refine h.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    change (P.map (Z n)).map J = P.map (J ∘ Z n)
    exact Measure.map_map hJ.measurable (hZ n)
  have hClose (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P.real {p | ε < dist (F n p) (G n p)})
      atTop (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem P
      (fun n ↦ measurableSet_lt measurable_const ((hF n).dist (hG n)))
    filter_upwards [hVague] with p hp
    have hPair := (hp false).dist (hp true)
    rw [dist_self] at hPair
    exact (hPair.eventually (Iio_mem_nhds hε)).mono (fun _ h ↦ not_lt_of_ge h.le)
  refine (tendsto_jointObservationLaw_of_dist_tendsto_zero P hZ hF hG hWeak hClose).congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  let M (A : BandMatrix (W n) (L n)) :=
    ((standardizedMatrixTrace A,C n A),C n (cutPeriodicWrap A))
  have hM : Measurable M := ((continuous_standardizedMatrixTrace _ _).measurable.prodMk (hC n)).prodMk
    ((hC n).comp (continuous_cutPeriodicWrap _ _).measurable)
  change P.map (M ∘ E n) = (matrixLaw (W n) (L n)).map M
  rw [← Measure.map_map hM (hE n),hMarg n]

end NHBandPoisson

