module

public import NHBandPoisson.ProportionalBandPoissonLaw
public import NHBandPoisson.JointSpectralPointProcessLaw
public import NHBandPoisson.WeakObservationLawStability
public import NHBandPoisson.LocalizedPoissonPointProcessLimit

/-! A finite independent family of submatrices has independent
limits on the common unfolding scale, with proportional intensities. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def independentPlanarLaws (μ : I → ProbabilityMeasure PlanarVagueMeasure) :
    ProbabilityMeasure (I → PlanarVagueMeasure) :=
  ⟨Measure.pi (fun i ↦ (μ i : Measure PlanarVagueMeasure)),inferInstance⟩

def independentProportionalPlanarPoissonLaw (p : I → Ioi (0:ℝ)) :
    ProbabilityMeasure (I → PlanarVagueMeasure) :=
  independentPlanarLaws (fun i ↦ proportionalPlanarPoissonLaw (p i))

theorem independentProportionalPlanarPoissonLaw_innerRegular (p : I → Ioi (0:ℝ)) :
    (independentProportionalPlanarPoissonLaw p : Measure (I→PlanarVagueMeasure)).InnerRegularWRT IsCompact IsOpen := by
  let D (q : I → PlanarVagueMeasure) (i : I) := PlanarVagueMeasure.dilate (inverseSqrtScale (p i)) (q i)
  have hD : Continuous D := continuous_pi (fun i ↦
    (PlanarVagueMeasure.continuous_dilate_fixed _).comp (continuous_apply i))
  have hMap : (jointUnitPlanarPoissonLaw (I:=I) : Measure (I→PlanarVagueMeasure)).map D=
      (independentProportionalPlanarPoissonLaw p : Measure (I→PlanarVagueMeasure)) := by
    unfold jointUnitPlanarPoissonLaw independentProportionalPlanarPoissonLaw independentPlanarLaws
    change (Measure.pi (fun _ : I ↦ (unitPlanarPoissonLaw : Measure PlanarVagueMeasure))).map D=_
    rw [Measure.pi_map_pi (fun i ↦ (PlanarVagueMeasure.continuous_dilate_fixed
      (inverseSqrtScale (p i))).measurable.aemeasurable)]
    rfl
  rw [← hMap]
  exact innerRegular_probabilityMeasure_map_continuous _ hD jointUnitPlanarPoissonLaw_innerRegular

theorem integral_independentPlanarLaws_jointLaplace (μ : I → ProbabilityMeasure PlanarVagueMeasure)
    (f : I → PlanarLaplaceTest) :
    (∫ q : I → PlanarVagueMeasure,(∏ i,(PlanarVagueMeasure.laplace (q i) (f i):ℝ)) ∂independentPlanarLaws μ)=
      ∏ i,(∫ q,(PlanarVagueMeasure.laplace q (f i):ℝ) ∂μ i) :=
  integral_fintype_prod_eq_prod (fun i q ↦ (PlanarVagueMeasure.laplace q (f i):ℝ))

theorem tendsto_independentPlanarLaws_of_tendsto
    (μ : ℕ → I → ProbabilityMeasure PlanarVagueMeasure) (ν : I → ProbabilityMeasure PlanarVagueMeasure)
    (hν : (independentPlanarLaws ν : Measure (I→PlanarVagueMeasure)).InnerRegularWRT IsCompact IsOpen)
    (h : ∀ i,Tendsto (fun n ↦ μ n i) atTop (𝓝 (ν i))) :
    Tendsto (fun n ↦ independentPlanarLaws (μ n)) atTop (𝓝 (independentPlanarLaws ν)) := by
  apply PlanarVagueMeasure.tendsto_of_jointLaplace hν
  intro f
  simp_rw [integral_independentPlanarLaws_jointLaplace]
  exact tendsto_finsetProd Finset.univ fun i _ ↦
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h i) (bandPointProcessLaplaceTest (f i))

end NHBandPoisson
