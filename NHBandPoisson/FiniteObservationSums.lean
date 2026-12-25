module

public import NHBandPoisson.FiniteObservationAtoms

/-! Finite sums of weak Borel observations preserve continuity and
multiply their Laplace coordinates. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace NHBandPoisson.FiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable {I : Type*} [Fintype I]

def finiteSum (p : I→FiniteBorelObservation X) : FiniteBorelObservation X :=
  ⟨∑ i,(p i).finiteMeasure⟩

theorem continuous_finiteSum : Continuous (finiteSum (I:=I) (X:=X)) :=
  isEmbedding_finiteMeasure.isInducing.continuous_iff.mpr
    (continuous_finsetSum _ fun i _ ↦ isEmbedding_finiteMeasure.continuous.comp (continuous_apply i))

theorem laplace_finiteSum (p : I→FiniteBorelObservation X) (f : Test X) :
    (laplace (finiteSum p) f:ℝ)=∏ i,(laplace (p i) f:ℝ) := by
  simp_rw [laplace_coe_eq_exp_integral]
  unfold finiteSum
  rw [FiniteMeasure.toMeasure_sum]
  have hI (i : I) : Integrable (fun x ↦ (f x:ℝ)) ((p i).finiteMeasure:Measure X) :=
    BoundedContinuousFunction.integrable (μ:=((p i).finiteMeasure:Measure X))
      (f.comp (fun x : ℝ≥0 ↦ (x:ℝ)) NNReal.isometry_coe.lipschitzWith)
  rw [integral_finsetSum_measure (μ:=fun i : I ↦ ((p i).finiteMeasure:Measure X)) (fun i _ ↦ hI i),
    ← Finset.sum_neg_distrib,Real.exp_sum]

end NHBandPoisson.FiniteBorelObservation
