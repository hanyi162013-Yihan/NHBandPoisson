module

public import NHBandPoisson.CrossoverPoissonLocatedCoupling
public import NHBandPoisson.CommonMarginalCouplings
public import Mathlib.Probability.Kernel.Composition.Prod

/-! The Bernoulli-to-Poisson coupling varies measurably with the
success probability and with the conditional location kernel. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem measurable_crossoverPoissonMeasure : Measurable poissonMeasure := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [poissonMeasure,Measure.sum_apply _ hS,Measure.smul_apply,smul_eq_mul]
  exact Measurable.tsum (fun n ↦
    (((measurable_subtype_coe.neg.exp.mul (measurable_subtype_coe.pow_const n)).div_const
      (n.factorial:ℝ)).ennreal_ofReal).mul_const _)

theorem measurable_crossoverBernoulliPoissonCountCoupling :
    Measurable crossoverBernoulliPoissonCountCoupling := by
  let Q (p : unitInterval) := poissonMeasure (unitInterval.toNNReal p)
  have hNN : Measurable (unitInterval.toNNReal : unitInterval → ℝ≥0) := by
    have hEq (p : unitInterval) : (ENNReal.ofReal (p:ℝ)).toNNReal=unitInterval.toNNReal p := by
      rw [← unitInterval.coe_toNNReal p,ENNReal.ofReal_coe_nnreal,ENNReal.toNNReal_coe]
    simpa only [hEq] using
      (measurable_subtype_coe : Measurable (fun p : unitInterval ↦ (p:ℝ))).ennreal_ofReal.ennreal_toNNReal
  have hQ : Measurable Q := measurable_crossoverPoissonMeasure.comp hNN
  have hS : MeasurableSet ({0}ᶜ : Set ℕ) := (measurableSet_singleton _).compl
  have hR : Measurable (fun p ↦ (Q p).restrict ({0}ᶜ : Set ℕ)) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS'
    simp only [Measure.restrict_apply hS']
    exact (Measure.measurable_coe (hS'.inter hS)).comp hQ
  have hC := (Measure.measurable_map (fun n : ℕ ↦ ((1:ℕ),n)) Measurable.of_discrete).comp hR
  have hu : Measurable (fun p : unitInterval ↦ (p:ℝ)) := measurable_subtype_coe
  exact (hC.add ((measurable_const.sub hu).ennreal_ofReal.smul_measure _)).add
    ((hu.sub (measurable_const.sub hu.neg.exp)).ennreal_ofReal.smul_measure _)

/-- The scalar count coupling when the success probability depends on
the observed base point. -/
def crossoverBernoulliPoissonKernel {Ω : Type*} [MeasurableSpace Ω]
    (p : Ω → unitInterval) (hp : Measurable p) : Kernel Ω (ℕ × ℕ) where
  toFun x := crossoverBernoulliPoissonCountCoupling (p x)
  measurable' := measurable_crossoverBernoulliPoissonCountCoupling.comp hp

instance {Ω : Type*} [MeasurableSpace Ω] (p : Ω → unitInterval) (hp : Measurable p) :
    IsMarkovKernel (crossoverBernoulliPoissonKernel p hp) where
  isProbabilityMeasure x :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst : Measurable (Prod.fst : ℕ×ℕ→ℕ)).aemeasurable).mp
      (by change IsProbabilityMeasure ((crossoverBernoulliPoissonCountCoupling (p x)).map Prod.fst)
          rw [(crossoverBernoulliPoissonCountCoupling_spec (p x)).1]
          infer_instance)

def crossoverLocatedBernoulliPoissonKernel {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Fintype I] (p : Ω → unitInterval) (hp : Measurable p) (ν : Kernel Ω X) [IsMarkovKernel ν]
    (D : I → Set X) : Kernel Ω ((I → ℕ) × (I → ℕ)) :=
  ((crossoverBernoulliPoissonKernel p hp) ×ₖ independentKernelProduct (fun _ : ℕ ↦ ν)).map
    (crossoverLocatedCountPair D)

theorem crossoverLocatedBernoulliPoissonKernel_apply {Ω X I : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [Fintype I]
    (p : Ω → unitInterval) (hp : Measurable p) (ν : Kernel Ω X) [IsMarkovKernel ν]
    {D : I → Set X} (hD : ∀ i,MeasurableSet (D i)) (x : Ω) :
    crossoverLocatedBernoulliPoissonKernel p hp ν D x =
      crossoverLocatedBernoulliPoissonCountCoupling (p x) (ν x) D := by
  rw [crossoverLocatedBernoulliPoissonKernel,Kernel.map_apply _ (measurable_crossoverLocatedCountPair hD),
    Kernel.prod_apply]
  rfl

theorem isMarkovKernel_crossoverLocatedBernoulliPoissonKernel {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype I]
    (p : Ω → unitInterval) (hp : Measurable p) (ν : Kernel Ω X) [IsMarkovKernel ν]
    {D : I → Set X} (hD : ∀ i,MeasurableSet (D i)) :
    IsMarkovKernel (crossoverLocatedBernoulliPoissonKernel p hp ν D) :=
  Kernel.IsMarkovKernel.map _ (measurable_crossoverLocatedCountPair hD)

end NHBandPoisson
