module

public import NHBandPoisson.IndependentEmpiricalWeakLimit
public import NHBandPoisson.CountableSeparatedSpectraLimit
public import Mathlib.Probability.Independence.InfinitePi

/-! When matrices at different sizes are sampled independently, the
empirical law of the unfolded configurations converges almost surely
to the Poisson law along the full sequence of sample sizes. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

def independentBandMatrixLaw (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) (W L : ℕ → ℕ) :
    Measure ((n : ℕ) → BandMatrix (W n) (L n)) :=
  Measure.infinitePi (fun n ↦ μ (W n) (L n))

instance (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (μ W L)] (W L : ℕ → ℕ) :
    IsProbabilityMeasure (independentBandMatrixLaw μ W L) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun n ↦ μ (W n) (L n))))

theorem ae_tendsto_empirical_of_independentBandMatrixLaw
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]
    [SecondCountableTopology X]
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (μ W L)]
    (W L : ℕ → ℕ) (F : ∀ n,BandMatrix (W n) (L n) → X) (hF : ∀ n,Measurable (F n))
    {Q : ProbabilityMeasure X} (hQ : Tendsto (fun n ↦ observationLaw (μ (W n) (L n)) (hF n)) atTop (𝓝 Q))
    (hInner : (Q : Measure X).InnerRegularWRT IsCompact IsOpen) :
    ∀ᵐ A ∂independentBandMatrixLaw μ W L,
      Tendsto (fun n ↦ empiricalObservationLaw (fun k ↦ F k (A k)) n) atTop (𝓝 Q) := by
  let P := independentBandMatrixLaw μ W L
  let G (n : ℕ) (A : ∀ i,BandMatrix (W i) (L i)) := F n (A n)
  have hG n : Measurable (G n) := (hF n).comp (measurable_pi_apply n)
  have hLaw n : observationLaw P (hG n)=observationLaw (μ (W n) (L n)) (hF n) := by
    apply ProbabilityMeasure.toMeasure_injective
    have hEval : P.map (fun A ↦ A n)=μ (W n) (L n) := Measure.infinitePi_map_eval _ n
    change P.map (F n ∘ (fun A ↦ A n))=(μ (W n) (L n)).map (F n)
    rw [← Measure.map_map (hF n) (measurable_pi_apply n),hEval]
  apply ae_tendsto_empiricalObservationLaw P G hG (iIndepFun_infinitePi hF) _ hInner
  simpa only [hLaw] using hQ

def BulkIndependentEmpiricalPoisson (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ → ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ,(∀ n,z n∈bulk δ) →
      let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
      ∀ᵐ A ∂independentBandMatrixLaw μ W L,
        Tendsto (fun n ↦ empiricalObservationLaw (fun k ↦ PlanarVagueMeasure.ofFinite
          (fun j ↦ (s k:ℂ)*(orderedEigenvalues (A k) j-z k))) n)
          atTop (𝓝 unitPlanarPoissonLaw)

theorem bulkIndependentEmpiricalPoisson_of_pointProcess
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)] {ν : ℕ → ℂ → ℝ}
    (hLimit : ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ → ℕ,
      (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ z : ℕ → ℂ,(∀ n,z n∈bulk δ) →
        Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ (W n) (L n))
          (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n)) atTop (𝓝 unitPlanarPoissonLaw)) :
    BulkIndependentEmpiricalPoisson μ ν := by
  intro δ hδ hδ' W L hW hL hN hScale z hz s
  let F (n : ℕ) (A : BandMatrix (W n) (L n)) := PlanarVagueMeasure.ofFinite
    (fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n))
  have hF n : Measurable (F n) := PlanarVagueMeasure.continuous_ofFinite.measurable.comp
    (measurable_unfoldedRingEigenvalues (s n) (z n))
  exact ae_tendsto_empirical_of_independentBandMatrixLaw μ W L F hF
    (hLimit δ hδ hδ' W L hW hL hN hScale z hz) unitPlanarPoissonLaw_innerRegular

universe u

def BulkCountableSeparatedIndependentEmpiricalSpectra (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ → ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (C : Type u) [Countable C],∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
        (∀ n,0≤R n) → (∀ n c,‖a n c‖≤R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) →
        (∀ c c',c≠c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
        ∀ z : ℕ → ℂ,(∀ n,z n∈bulk δ) →
          let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let v (n : ℕ) (c : C) := z n+a n c/(s n:ℂ)
          ∀ᵐ A ∂independentBandMatrixLaw μ W L,
            Tendsto (fun n ↦ empiricalObservationLaw (fun k ↦
              jointScaledBandConfiguration (fun _ : C ↦ s k) (v k) (A k)) n)
              atTop (𝓝 (countableUnitPlanarPoissonLaw C)) ∧
            Tendsto (fun n ↦ empiricalObservationLaw (fun k ↦ jointScaledBandConfiguration
              (fun c ↦ Real.sqrt (((W k*L k:ℕ):ℝ)*bulkMeanDensityLimit (W k) (v k c))) (v k) (A k)) n)
              atTop (𝓝 (countableUnitPlanarPoissonLaw C))

theorem bulkCountableSeparatedIndependentEmpiricalSpectra_of_pointProcess
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hLimit : BulkCountableSeparatedFullSpectrumLimit.{u} μ) :
    BulkCountableSeparatedIndependentEmpiricalSpectra.{u} μ := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz s v
  have hWeak := hLimit δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz
  have hRun (r : ℕ → C → ℝ)
      (h : Tendsto (fun n ↦ jointScaledBandSpectralPointProcessLaw (μ (W n) (L n)) (r n) (v n))
        atTop (𝓝 (countableUnitPlanarPoissonLaw C))) :
      ∀ᵐ A ∂independentBandMatrixLaw μ W L,
        Tendsto (fun n ↦ empiricalObservationLaw (fun k ↦ jointScaledBandConfiguration (r k) (v k) (A k)) n)
          atTop (𝓝 (countableUnitPlanarPoissonLaw C)) :=
    ae_tendsto_empirical_of_independentBandMatrixLaw μ W L
      (fun n ↦ jointScaledBandConfiguration (r n) (v n))
      (fun n ↦ measurable_jointScaledBandConfiguration (r n) (v n)) h (countableUnitPlanarPoissonLaw_innerRegular C)
  filter_upwards [hRun _ hWeak.1,hRun _ hWeak.2] with A h₁ h₂
  exact ⟨h₁,h₂⟩

end NHBandPoisson
