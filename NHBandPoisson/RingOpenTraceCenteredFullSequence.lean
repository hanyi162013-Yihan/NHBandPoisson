module

public import NHBandPoisson.RingOpenTraceCenteredPoissonLimit
public import NHBandPoisson.WeakObservationAlmostSureCoupling

/-! The two centered views and the actual trace admit a full-sequence
coupling that preserves each underlying periodic matrix marginal. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem measurePreserving_traceCenteredMatrix_ring {W L : ℕ} (hW : 0 < W) (hL : 0 < L) :
    MeasurePreserving traceCenteredMatrix (matrixLaw W L) (centeredRingLaw W L) := by
  refine ⟨(continuous_traceCenteredMatrix W L).measurable, ?_⟩
  have h := congrArg (Measure.map Prod.snd) (matrixLaw_map_meanTrace_traceCenteredMatrix hW hL)
  rw [Measure.map_map measurable_snd
    ((continuous_matrixMeanTrace W L).measurable.prodMk (continuous_traceCenteredMatrix W L).measurable),
    Measure.map_snd_prod,measure_univ,one_smul] at h
  exact h

def BulkRingOpenTraceCenteredFullSequenceLimit : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → (∀ n, z n ∈ bulk δ) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∃ P : Measure (((ℂ × PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map (fun p ↦ p.1.1) = (circularGaussian 1).prod PlanarPoissonSample.law ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      (∀ n, P.map (fun p ↦ traceCenteredMatrix (p.2 n)) = centeredRingLaw (W n) (L n)) ∧
      (∀ n, P.map (fun p ↦ cutPeriodicWrap (traceCenteredMatrix (p.2 n))) = centeredOpenLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P,
        Tendsto (fun n ↦ standardizedMatrixTrace (p.2 n)) atTop (𝓝 p.1.1.1) ∧
        ∀ b : Bool, Tendsto (fun n ↦
          let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          scaledSpectralConfiguration s (z n) (cutPairView (traceCenteredMatrix (p.2 n)) b))
            atTop (𝓝 (PlanarPoissonSample.configuration p.1.1.2))

set_option maxHeartbeats 5500000 in
theorem bulkRingOpenTraceCenteredFullSequenceLimit_of_weak
    (h : BulkRingOpenTraceCenteredPoissonLimit) : BulkRingOpenTraceCenteredFullSequenceLimit := by
  intro δ hδ hδ' W L z hW hL hz hN hScale
  let Y := ℂ × PlanarPoissonSample.State
  let ν : Measure Y := (circularGaussian 1).prod PlanarPoissonSample.law
  let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let C (n : ℕ) := scaledSpectralConfiguration (W := W n) (L := L n) (s n) (z n)
  let A (n : ℕ) (M : BandMatrix (W n) (L n)) :=
    ((standardizedMatrixTrace M,C n (traceCenteredMatrix M)),C n (cutPeriodicWrap (traceCenteredMatrix M)))
  let Z (p : Y) := ((p.1,PlanarPoissonSample.configuration p.2),PlanarPoissonSample.configuration p.2)
  have hC (n : ℕ) : Measurable (C n) := measurable_scaledSpectralConfiguration _ _
  have hCent (n : ℕ) := (continuous_traceCenteredMatrix (W n) (L n)).measurable
  have hCut (n : ℕ) := (continuous_cutPeriodicWrap (W n) (L n)).measurable
  have hA (n : ℕ) : Measurable (A n) :=
    ((continuous_standardizedMatrixTrace _ _).measurable.prodMk ((hC n).comp (hCent n))).prodMk
      ((hC n).comp ((hCut n).comp (hCent n)))
  let V (p : Y) := (p.1,PlanarPoissonSample.configuration p.2)
  let J (p : ℂ × PlanarVagueMeasure) := (p,p.2)
  have hConfig := PlanarPoissonSample.continuous_configuration.measurable
  have hV : Measurable V := measurable_fst.prodMk (hConfig.comp measurable_snd)
  have hJ : Measurable J := measurable_id.prodMk measurable_snd
  have hZ : Measurable Z := hJ.comp hV
  have hTarget : observationLaw ν hZ = ringOpenTracePoissonLaw := by
    have hProd : ν.map V =
        (circularGaussian 1).prod (unitPlanarPoissonLaw : Measure PlanarVagueMeasure) := by
      change ((circularGaussian 1).prod PlanarPoissonSample.law).map
        (Prod.map id PlanarPoissonSample.configuration) = _
      rw [← Measure.map_prod_map _ _ measurable_id hConfig,Measure.map_id]
      rfl
    apply ProbabilityMeasure.toMeasure_injective
    change ν.map (J ∘ V) = ((circularGaussian 1).prod
      (unitPlanarPoissonLaw : Measure PlanarVagueMeasure)).map J
    rw [← Measure.map_map hJ hV,hProd]
  have hWeak : Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n)) (hA n))
      atTop (𝓝 (observationLaw ν hZ)) := hTarget.symm ▸ h δ hδ hδ' W L z hW hL hz hN hScale
  obtain ⟨P,hP,hMarg,hAS⟩ := exists_fullSequenceObservationCoupling_of_pseudometrizable
    (fun n ↦ matrixLaw (W n) (L n)) ν A hA Z hZ hWeak
  let Ω := (Y × ℝ) × (∀ n, BandMatrix (W n) (L n))
  have hE (n : ℕ) : Measurable (fun p : Ω ↦ p.2 n) := (measurable_pi_apply n).comp measurable_snd
  have hCR (n : ℕ) : P.map (fun p : Ω ↦ traceCenteredMatrix (p.2 n)) = centeredRingLaw (W n) (L n) := by
    have hL' : 0 < L n := by have := hL n; omega
    change P.map (traceCenteredMatrix ∘ fun p : Ω ↦ p.2 n) = _
    rw [← Measure.map_map (hCent n) (hE n),hMarg n, (measurePreserving_traceCenteredMatrix_ring (hW n) hL').map_eq]
  have hCO (n : ℕ) : P.map (fun p : Ω ↦ cutPeriodicWrap (traceCenteredMatrix (p.2 n))) =
      centeredOpenLaw (W n) (L n) := by
    change P.map (cutPeriodicWrap ∘ fun p : Ω ↦ traceCenteredMatrix (p.2 n)) = _
    have hM : Measurable (fun p : Ω ↦ traceCenteredMatrix (p.2 n)) := (hCent n).comp (hE n)
    rw [← Measure.map_map (hCut n) hM,hCR n,centeredOpenLaw]
  refine ⟨P,hP,hMarg,hCR,hCO,?_⟩
  filter_upwards [hAS] with p hp
  refine ⟨(continuous_fst.fst.tendsto _).comp hp,?_⟩
  intro b
  cases b
  · exact (continuous_fst.snd.tendsto _).comp hp
  · exact (continuous_snd.tendsto _).comp hp

end NHBandPoisson

