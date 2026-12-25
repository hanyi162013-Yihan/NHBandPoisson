module

public import PeriodicBands.GreedyProjectionTrial
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # Borel measurability of the explicit greedy projection update

No basis or subspace is chosen as a function of the revealed rows.
The normalization is defined even at zero and is Borel everywhere.
-/

@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap InnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem greedyProjectionResidual_continuous (k : ℕ) :
    Continuous (fun z : (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) ×
      EuclideanSpace ℂ (Fin k) => greedyProjectionResidual z.1 z.2) := by
  unfold greedyProjectionResidual
  exact continuous_snd.sub (continuous_fst.clm_apply continuous_snd)

theorem greedyProjectionUnitResidual_measurable (k : ℕ) :
    Measurable (fun z : (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) ×
      EuclideanSpace ℂ (Fin k) => greedyProjectionUnitResidual z.1 z.2) := by
  unfold greedyProjectionUnitResidual
  have h := (greedyProjectionResidual_continuous k).measurable
  exact (Complex.measurable_ofReal.comp h.norm.inv).smul h

theorem greedyProjectionUpdate_measurable (k : ℕ) :
    Measurable (fun z : (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) ×
      EuclideanSpace ℂ (Fin k) => greedyProjectionUpdate z.1 z.2) := by
  have hRank : Continuous (fun u : EuclideanSpace ℂ (Fin k) => InnerProductSpace.rankOne ℂ u u) := by
    simp only [InnerProductSpace.rankOne_def]
    exact isBoundedBilinearMap_smulRight.continuous.comp₂ (innerSL ℂ).continuous continuous_id
  exact measurable_fst.add (hRank.measurable.comp (greedyProjectionUnitResidual_measurable k))

theorem greedyProjectionTrial_measurable (k : ℕ) (τ : ℝ) :
    Measurable (fun z : (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) ×
      EuclideanSpace ℂ (Fin k) => greedyProjectionTrial τ z.1 z.2) := by
  exact Measurable.ite (measurableSet_lt (greedyProjectionResidual_continuous k).measurable.norm
    measurable_const) measurable_fst (greedyProjectionUpdate_measurable k)

end PeriodicBands
