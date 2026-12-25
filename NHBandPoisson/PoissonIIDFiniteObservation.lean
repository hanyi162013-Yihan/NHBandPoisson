module

public import NHBandPoisson.PoissonIIDSample
public import NHBandPoisson.FiniteObservationSums
public import NHBandPoisson.FiniteObservationVagueTopology
public import NHBandPoisson.WeakObservationLawStability

/-! A Poisson number of iid marks defines a finite point observation.
Independent observations with a common mark law superpose by adding rates. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace NHBandPoisson

open FiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T1Space X]

def iidFiniteObservation (p : PoissonIIDSample X) : FiniteBorelObservation X :=
  ofAtoms (Finset.range p.1) p.2

theorem continuous_iidFiniteObservation : Continuous (iidFiniteObservation (X := X)) := by
  apply continuous_prod_of_discrete_left.mpr
  intro n
  exact continuous_ofAtoms (Finset.range n)

def poissonIIDObservationProbability [SecondCountableTopology X] (a : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] :
    ProbabilityMeasure (FiniteBorelObservation X) :=
  observationLaw (poissonIIDLaw a ν) continuous_iidFiniteObservation.measurable

theorem integral_poissonIIDObservationProbability_laplace [SecondCountableTopology X]
    (a : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (f : Test X) :
    (∫ p, (laplace p f : ℝ) ∂poissonIIDObservationProbability a ν) =
      Real.exp (-((a:ℝ)*(∫ x, 1-Real.exp (-(f x:ℝ)) ∂ν))) := by
  have hF : Continuous (fun p : FiniteBorelObservation X ↦ (laplace p f : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
  change (∫ p, (laplace p f : ℝ) ∂(poissonIIDLaw a ν).map iidFiniteObservation) = _
  rw [integral_map continuous_iidFiniteObservation.measurable.aemeasurable hF.measurable.aestronglyMeasurable]
  have he (p : PoissonIIDSample X) :
      (laplace (iidFiniteObservation p) f : ℝ) = poissonIIDLaplace (fun x ↦ (f x:ℝ)) p :=
    laplace_ofAtoms _ _ _
  simp_rw [he]
  exact integral_poissonIIDLaplace a ν (NNReal.continuous_coe.measurable.comp f.continuous.measurable)
    (fun x ↦ (f x).property)

theorem poissonIIDObservationProbability_innerRegular [PolishSpace X]
    (a : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] :
    (poissonIIDObservationProbability a ν : Measure (FiniteBorelObservation X)).InnerRegularWRT IsCompact IsOpen := by
  let P : ProbabilityMeasure (PoissonIIDSample X) := ⟨poissonIIDLaw a ν,inferInstance⟩
  exact innerRegular_probabilityMeasure_map_continuous P continuous_iidFiniteObservation
    (innerRegularWRT_isCompact_isOpen _)

set_option maxHeartbeats 9800000 in
theorem map_pi_poissonIIDObservationProbability_finiteSum
    [PolishSpace X] [LocallyCompactSpace X]
    {I : Type*} [Fintype I] (a : I → ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] :
    (Measure.pi (fun i ↦ (poissonIIDObservationProbability (a i) ν :
      Measure (FiniteBorelObservation X)))).map finiteSum =
        (poissonIIDObservationProbability (∑ i,a i) ν : Measure (FiniteBorelObservation X)) := by
  let μ (i : I) := (poissonIIDObservationProbability (a i) ν : Measure (FiniteBorelObservation X))
  let P := observationLaw (Measure.pi μ) (continuous_finiteSum (I := I) (X := X)).measurable
  let Q := poissonIIDObservationProbability (∑ i,a i) ν
  have hLaplace (f : Test X) : (∫ p,(laplace p f:ℝ) ∂P) = ∫ p,(laplace p f:ℝ) ∂Q := by
    have hF : Continuous (fun p : FiniteBorelObservation X ↦ (laplace p f : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
    change (∫ p,(laplace p f:ℝ) ∂(Measure.pi μ).map finiteSum) = _
    rw [integral_map continuous_finiteSum.measurable.aemeasurable hF.measurable.aestronglyMeasurable]
    simp_rw [laplace_finiteSum]
    rw [integral_fintype_prod_eq_prod (fun _ (p : FiniteBorelObservation X) ↦ (laplace p f:ℝ))]
    change (∏ i, ∫ p,(laplace p f:ℝ) ∂poissonIIDObservationProbability (a i) ν) =
      ∫ p,(laplace p f:ℝ) ∂poissonIIDObservationProbability (∑ i,a i) ν
    simp_rw [integral_poissonIIDObservationProbability_laplace]
    rw [← Real.exp_sum,NNReal.coe_sum,Finset.sum_mul,Finset.sum_neg_distrib]
  have hConv : Tendsto (fun _ : ℕ ↦ P) atTop (𝓝 Q) := by
    apply FiniteBorelObservation.tendsto_of_laplace (poissonIIDObservationProbability_innerRegular _ _)
    intro f
    rw [hLaplace f]
    exact tendsto_const_nhds
  exact congrArg (fun p : ProbabilityMeasure (FiniteBorelObservation X) ↦
    (p : Measure (FiniteBorelObservation X))) (tendsto_nhds_unique tendsto_const_nhds hConv)

end NHBandPoisson
