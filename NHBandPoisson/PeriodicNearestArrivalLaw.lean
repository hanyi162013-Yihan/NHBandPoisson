module

public import NHBandPoisson.PeriodicNearestMarkedCoupling
public import NHBandPoisson.PoissonArrivalGammaLaw

/-! Each fixed nearest eigenvalue has a gamma radial-area limit
jointly with an independent uniform block location. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function
open scoped Topology

namespace NHBandPoisson

theorem MarkedPoissonSample.map_law_nearestAreaAndLocation (r : ℕ) :
    law.map (fun x ↦ (radialArea (nearestMarkedPoint x r).1, (nearestMarkedPoint x r).2)) =
      (gammaMeasure ((r : ℝ) + 1) 1).prod uniformBlockLocationLaw := by
  let F (x : State) := (PlanarPoissonSample.radialAreaArrival (forgetLocations x), nearestLocationMarks x)
  let G := Prod.map (eval r : (ℕ → ℝ) → ℝ) (eval r : (ℕ → ℝ) → ℝ)
  have hF : Measurable F :=
    (PlanarPoissonSample.measurable_radialAreaArrival.comp measurable_forgetLocations).prodMk
      ((measurable_readSelectedLocations PlanarPoissonSample.measurable_radialLabel).comp
        (measurable_forgetLocations.prodMk measurable_locationArray))
  have hG : Measurable G := (measurable_pi_apply r).prodMap (measurable_pi_apply r)
  change law.map (G ∘ F) = _
  rw [← Measure.map_map hG hF, map_law_radialAreaArrivals_and_locations]
  unfold G
  rw [← Measure.map_prod_map _ _ (measurable_pi_apply r) (measurable_pi_apply r),
    Measure.infinitePi_map_eval, Measure.map_map (measurable_pi_apply r)
      PlanarPoissonSample.measurable_radialAreaArrival]
  exact congrArg (fun μ : Measure ℝ ↦ μ.prod uniformBlockLocationLaw)
    (PlanarPoissonSample.map_law_radialAreaArrival_gamma r)

def nearestAreaAndLocation (r : ℕ) (maximizer b : Bool) (p : OrderedMarkedPoints) : ℝ × ℝ :=
  (radialArea (p r maximizer b).1, (p r maximizer b).2)

theorem continuous_nearestAreaAndLocation (r : ℕ) (maximizer b : Bool) :
    Continuous (nearestAreaAndLocation r maximizer b) := by
  have h : Continuous (fun p : OrderedMarkedPoints ↦ p r maximizer b) :=
    (continuous_apply b).comp ((continuous_apply maximizer).comp (continuous_apply r))
  exact (continuous_radialArea.comp (continuous_fst.comp h)).prodMk (continuous_snd.comp h)

def nearestAreaAndLocationLaw (r : ℕ) : ProbabilityMeasure (ℝ × ℝ) := by
  have : IsProbabilityMeasure (gammaMeasure ((r : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  exact ⟨(gammaMeasure ((r : ℝ) + 1) 1).prod uniformBlockLocationLaw, inferInstance⟩

def BulkPeriodicNearestArrivalLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ (r : ℕ) (maximizer b : Bool),
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
        ((continuous_nearestAreaAndLocation r maximizer b).measurable.comp
          (measurable_periodicOrderedMarkedPoints (s n) (z n)))) atTop (𝓝 (nearestAreaAndLocationLaw r))

theorem bulkPeriodicNearestArrivalLaw_of_markedLaw
    (hLaw : BulkPeriodicNearestMarkedLaw) : BulkPeriodicNearestArrivalLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz r m b s
  let f := nearestAreaAndLocation r m b
  have hf : Continuous f := continuous_nearestAreaAndLocation r m b
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n ↦ observationLaw (matrixLaw (W n) (L n)) (measurable_periodicOrderedMarkedPoints (s n) (z n)))
    (observationLaw MarkedPoissonSample.law measurable_poissonOrderedMarkedPoints)
    (hLaw δ hδ hδ' W L hW hL hN hScale z hz) hf
  have hSource n :
      (observationLaw (matrixLaw (W n) (L n)) (measurable_periodicOrderedMarkedPoints (s n) (z n))).map f =
        observationLaw (matrixLaw (W n) (L n)) (hf.measurable.comp
          (measurable_periodicOrderedMarkedPoints (s n) (z n))) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hf.measurable (measurable_periodicOrderedMarkedPoints (s n) (z n))
  have hTarget : (observationLaw MarkedPoissonSample.law measurable_poissonOrderedMarkedPoints).map f =
      nearestAreaAndLocationLaw r := by
    apply ProbabilityMeasure.toMeasure_injective
    change (MarkedPoissonSample.law.map poissonOrderedMarkedPoints).map f = _
    rw [Measure.map_map hf.measurable measurable_poissonOrderedMarkedPoints]
    exact MarkedPoissonSample.map_law_nearestAreaAndLocation r
  simpa only [hSource, hTarget] using h

end NHBandPoisson
