module

public import NHBandPoisson.CrossoverBrownianBridgeLaw
public import NHBandPoisson.CrossoverRankOneWinding
public import NHBandPoisson.UnitIntervalNormalizedMassGaps

/-! The continuum rank-one Palm profile is the normalized exponential
of a Brownian bridge shifted by the covariance difference at the
two winding marks. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval, ℝ)
local notation "A" => AddCircle (1:ℝ)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverRankOneMarkTime (s : A) : unitInterval :=
  let x := AddCircle.measurableEquivIoc (1:ℝ) 0 s
  ⟨x.val,x.property.1.le,by simpa only [zero_add] using x.property.2⟩

theorem measurable_crossoverRankOneMarkTime : Measurable crossoverRankOneMarkTime := by
  apply Measurable.subtype_mk
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1:ℝ) 0).measurable

theorem continuous_crossoverBridgeDrift (T : ℝ) :
    Continuous (fun p : unitInterval×unitInterval ↦ crossoverBridgeDrift T p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (unitInterval×unitInterval)×unitInterval ↦ T*
    (unitIntervalBridgeCovarianceKernel p.2 p.1.1-unitIntervalBridgeCovarianceKernel p.2 p.1.2))
  have hTime : Continuous (fun p : (unitInterval×unitInterval)×unitInterval ↦ (p.2:ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hFirst : Continuous (fun p : (unitInterval×unitInterval)×unitInterval ↦ (p.1.1:ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hSecond : Continuous (fun p : (unitInterval×unitInterval)×unitInterval ↦ (p.1.2:ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  exact continuous_const.mul
    ((continuous_unitIntervalBridgeCovarianceKernel.comp (hTime.prodMk hFirst)).sub
      (continuous_unitIntervalBridgeCovarianceKernel.comp (hTime.prodMk hSecond)))

def crossoverRankOnePalmProfile (T : ℝ) (p : P×(A×A)) : P :=
  unitIntervalNormalizedExponentialPath 1
    (p.1+crossoverBridgeDrift T (crossoverRankOneMarkTime p.2.1) (crossoverRankOneMarkTime p.2.2))

theorem measurable_crossoverRankOnePalmProfile (T : ℝ) :
    Measurable (crossoverRankOnePalmProfile T) := by
  exact (continuous_unitIntervalNormalizedExponentialPath 1).measurable.comp
    (measurable_fst.add ((continuous_crossoverBridgeDrift T).measurable.comp
      ((measurable_crossoverRankOneMarkTime.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_crossoverRankOneMarkTime.comp (measurable_snd.comp measurable_snd)))))

def crossoverRankOnePalmProfileLaw (T : ℝ≥0) : Measure P :=
  (Measure.prod (crossoverBrownianBridgePathLaw T : Measure P) (crossoverRankOneMarkLaw T)).map
    (crossoverRankOnePalmProfile T)

theorem isProbabilityMeasure_crossoverRankOnePalmProfileLaw {T : ℝ≥0} (hT : 0<T) :
    IsProbabilityMeasure (crossoverRankOnePalmProfileLaw T) := by
  let _ : IsProbabilityMeasure (crossoverRankOneMarkLaw T) := isProbabilityMeasure_crossoverRankOneMarkLaw hT
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_crossoverRankOnePalmProfile T).aemeasurable).mpr inferInstance

theorem ae_crossoverRankOnePalmProfileLaw_normalized (T : ℝ≥0) :
    ∀ᵐ f ∂crossoverRankOnePalmProfileLaw T, unitIntervalPathMean f=1 ∧ ∀ x, 0<f x := by
  unfold crossoverRankOnePalmProfileLaw
  refine (ae_map_iff (measurable_crossoverRankOnePalmProfile T).aemeasurable ?_).mpr ?_
  · have he : {f : P | unitIntervalPathMean f=1 ∧ ∀ x, 0<f x}=
        {f : P | unitIntervalPathMean f=1} ∩
          {f : P | f ∈ {g : P | ∀ x, 0<g x}} := rfl
    rw [he]
    apply MeasurableSet.inter (measurableSet_eq_fun unitIntervalPathMean.continuous.measurable measurable_const)
    have hOpen : IsOpen {g : P | ∀ x, 0<g x} := by
      simpa only [Set.MapsTo,Set.mem_univ,Set.mem_Ioi,true_implies] using
        ContinuousMap.isOpen_setOfPred_mapsTo (K:=(Set.univ : Set unitInterval))
          isCompact_univ (isOpen_Ioi (a:=(0:ℝ)))
    exact hOpen.measurableSet
  · exact Filter.Eventually.of_forall fun p ↦ ⟨unitIntervalPathMean_normalizedExponentialPath 1 _,
      unitIntervalNormalizedExponentialPath_pos 1 _⟩

theorem crossoverBrownianBridgePathLaw_tilted_increment {T : ℝ} (hT : 0≤T) (s t : unitInterval) :
    ((crossoverBrownianBridgePathLaw T : Measure P).tilted (fun f ↦ f s-f t))=
      (crossoverBrownianBridgePathLaw T : Measure P).map (fun f ↦ f+crossoverBridgeDrift T s t) :=
  crossoverBrownianBridge_tilted_increment T _ (hasCrossoverBrownianBridgeMarginals_pathLaw hT) s t

end NHBandPoisson
