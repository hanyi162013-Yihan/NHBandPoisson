module

public import NHBandPoisson.PeriodicOrderedCountConditionedDirectionLimits
public import NHBandPoisson.PeriodicAnchorDirectionPointProcess
public import NHBandPoisson.ConditionedObservationMap

/-! The direction-marked vague law also converges after conditioning
on counts in bounded Borel spectral windows. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {m : ℕ} {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]

def dropAnchorDirectionCountLabel (p : SampledAnchorProfileCountObservation m × (ℕ → Y)) :
    SampledAnchorProfileJointObservation × (ℕ → Y) :=
  (p.1.1, p.2)

theorem continuous_dropAnchorDirectionCountLabel :
    Continuous (dropAnchorDirectionCountLabel (m := m) (Y := Y)) :=
  (continuous_fst.comp continuous_fst).prodMk continuous_snd

set_option maxHeartbeats 1500000 in
theorem tendsto_periodicCountConditionedAnchorDirectionPointProcessLaw
    [PseudoMetrizableSpace Y] [T2Space Y] [RegularSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) (left : Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (C : Set (Fin m → ℕ))
    {D : ∀ n, (Fin (W n) → ℝ) → Y} (hD : ∀ n, Measurable (D n)) (Q : ProbabilityMeasure Y)
    (hPos : 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C))
    (hOrdered : Tendsto (fun n ↦ periodicProjectedOrderedCountConditionedDirectionLaw (L := L n)
      (fun _ ↦ left) (s n) (z n) hB C (hD n)) atTop
      (𝓝 ((conditionedObservationLaw MarkedPoissonSample.law
        (measurable_poissonSampledAnchorProfileCountObservation hB) (poissonSpectralCountVectorEvent B C)).prod
        (iidOrderedAnchorDirectionLaw Q)))) :
    Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      (measurable_periodicAnchorDirectionPointProcess (L := L n) left (s n) (z n) (hD n))
      (sampledAnchorProfileCountVectorEvent (s n) (z n) B C)) atTop
      (𝓝 (observationLaw ((↑(conditionedObservationLaw MarkedPoissonSample.law measurable_id
          (poissonSpectralCountVectorEvent B C)) : Measure MarkedPoissonSample.State).prod
        (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y))) (measurable_poissonAnchorDirectionPointProcess left))) := by
  let E n := sampledAnchorProfileCountVectorEvent (W := W n) (L := L n) (s n) (z n) B C
  let E₀ := poissonSpectralCountVectorEvent B C
  let μ n := (↑(conditionedObservationLaw (fullOrientedLineAnchorLaw (W n) (L n)) measurable_id (E n)) :
    Measure (FullAnchorInput (W n) (L n)))
  let ν₀ := conditionedObservationLaw MarkedPoissonSample.law measurable_id E₀
  let K := iidOrderedAnchorDirectionLaw Q
  let ν := (ν₀ : Measure MarkedPoissonSample.State).prod (K : Measure (ℕ → Y))
  let R := dropAnchorDirectionCountLabel (m := m) (Y := Y)
  have hR := continuous_dropAnchorDirectionCountLabel (m := m) (Y := Y)
  let F n := periodicOrderedAnchorDirectionObservation (L := L n) left (s n) (z n) (D n)
  have hF n : Measurable (F n) := measurable_periodicOrderedAnchorDirectionObservation left (s n) (z n) (hD n)
  let G := poissonOrderedAnchorDirectionObservation (Y := Y)
  have hG : Measurable G := measurable_poissonOrderedAnchorDirectionObservation
  let P n := periodicProjectedOrderedCountConditionedDirectionLaw (L := L n)
    (fun _ ↦ left) (s n) (z n) hB C (hD n)
  let H := conditionedObservationLaw MarkedPoissonSample.law
    (measurable_poissonSampledAnchorProfileCountObservation hB) E₀
  have hWeak : Tendsto (fun n ↦ (P n).map R) atTop (𝓝 ((H.prod K).map R)) :=
    (ProbabilityMeasure.continuous_map hR).continuousAt.tendsto.comp hOrdered
  have hSource n : (P n).map R = observationLaw (μ n) (hF n) := by
    calc
      _ = conditionedObservationLaw (fullOrientedLineAnchorLaw (W n) (L n)) (hF n) (E n) :=
        map_conditionedObservationLaw _ (measurable_periodicOrderedAnchorCountDirectionObservation
          (fun _ ↦ left) (s n) (z n) hB (hD n)) (E n) hR.measurable
      _ = _ := (observationLaw_conditionedIdentity _ (hF n) (E n)).symm
  have hZ : (H.prod K).map R = observationLaw ν hG := by
    have hid : K.map id = K := ProbabilityMeasure.toMeasure_injective Measure.map_id
    have hDrop : H.map Prod.fst = observationLaw (ν₀ : Measure MarkedPoissonSample.State)
        measurable_poissonSampledAnchorProfileJointObservation := by
      calc
        _ = conditionedObservationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation E₀ :=
          map_conditionedObservationLaw _ (measurable_poissonSampledAnchorProfileCountObservation hB) E₀ measurable_fst
        _ = _ := (observationLaw_conditionedIdentity _ measurable_poissonSampledAnchorProfileJointObservation E₀).symm
    change (H.prod K).map (Prod.map Prod.fst id) = _
    rw [← ProbabilityMeasure.map_prod_map H K measurable_fst measurable_id, hid, hDrop]
    apply ProbabilityMeasure.toMeasure_injective
    change ((ν₀ : Measure MarkedPoissonSample.State).map poissonSampledAnchorProfileJointObservation).prod
        (K : Measure (ℕ → Y)) =
      ν.map (Prod.map poissonSampledAnchorProfileJointObservation id)
    rw [← Measure.map_prod_map _ _ measurable_poissonSampledAnchorProfileJointObservation measurable_id, Measure.map_id]
  have hTargetEscape : ∀ᵐ p ∂ν, escapesSpectralBalls anchorDirectionSpectrum (anchorDirectionPoints left (G p)) := by
    have hNZ : MarkedPoissonSample.law E₀ ≠ 0 :=
      fun he ↦ hPos.ne' ((congrArg ENNReal.toReal he).trans ENNReal.toReal_zero)
    have hAC : (ν₀ : Measure MarkedPoissonSample.State) ≪ MarkedPoissonSample.law := by
      change (↑(conditionedObservationLaw MarkedPoissonSample.law measurable_id E₀) : Measure MarkedPoissonSample.State) ≪ _
      rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hNZ, Measure.map_id]
      exact cond_absolutelyContinuous
    exact (measurePreserving_fst (μ := (ν₀ : Measure MarkedPoissonSample.State))
      (ν := (K : Measure (ℕ → Y)))).quasiMeasurePreserving.ae (hAC.ae_le ae_escapes_nearestMarkedSpectra)
  have hVague := tendsto_anchorDirectionPointProcessLaw_of_orderedObservations W L hN left s z hD μ ν hTargetEscape
    (by simpa only [hSource, hZ] using hWeak)
  have hFin n : observationLaw (μ n)
      (measurable_periodicAnchorDirectionPointProcess (L := L n) left (s n) (z n) (hD n)) =
        conditionedObservationLaw (fullOrientedLineAnchorLaw (W n) (L n))
          (measurable_periodicAnchorDirectionPointProcess (L := L n) left (s n) (z n) (hD n)) (E n) :=
    observationLaw_conditionedIdentity _ _ (E n)
  exact hVague.congr' (Eventually.of_forall hFin)

end NHBandPoisson
