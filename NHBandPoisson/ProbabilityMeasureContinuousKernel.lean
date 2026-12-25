module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! A continuous family of probability measures defines a Markov
kernel whose action is continuous for weak convergence. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory BoundedContinuousFunction

namespace NHBandPoisson

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def probabilityMeasureKernelOfContinuous (F : X→ProbabilityMeasure Y) (hF : Continuous F) : Kernel X Y :=
  ⟨fun x ↦ (F x:Measure Y),by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq isPiSystem_isOpen
    intro G hG
    apply LowerSemicontinuous.measurable
    rw [lowerSemicontinuous_iff_le_liminf]
    intro x
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hF.continuousAt hG⟩

instance (F : X→ProbabilityMeasure Y) (hF : Continuous F) :
    IsMarkovKernel (probabilityMeasureKernelOfContinuous F hF) where
  isProbabilityMeasure x := inferInstanceAs (IsProbabilityMeasure (F x:Measure Y))

def probabilityMeasureComposeKernel (K : Kernel X Y) [IsMarkovKernel K] (μ : ProbabilityMeasure X) :
    ProbabilityMeasure Y :=
  ⟨K ∘ₘ (μ:Measure X),inferInstance⟩

private theorem integral_probabilityMeasureComposeKernel (K : Kernel X Y) [IsMarkovKernel K]
    (μ : ProbabilityMeasure X) (f : Y→ᵇ ℝ) :
    (∫ y,f y ∂(probabilityMeasureComposeKernel K μ:Measure Y))=
      ∫ x,∫ y,f y ∂K x ∂(μ:Measure X) := by
  let L := Kernel.const Unit (μ:Measure X)
  have hComp : (K ∘ₖ L) ()=(probabilityMeasureComposeKernel K μ:Measure Y) := by
    rw [Kernel.comp_apply,Kernel.const_apply]
    rfl
  have hI : Integrable f ((K ∘ₖ L) ()) := f.integrable _
  rw [← hComp,Kernel.integral_comp hI,Kernel.const_apply]

theorem continuous_probabilityMeasureComposeKernel_of_continuous (F : X→ProbabilityMeasure Y) (hF : Continuous F) :
    Continuous (probabilityMeasureComposeKernel (probabilityMeasureKernelOfContinuous F hF)) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  let K := probabilityMeasureKernelOfContinuous F hF
  let g (x : X) := ∫ y,f y ∂(F x:Measure Y)
  have hg : Continuous g := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hF
  have hBound (x : X) : ‖g x‖≤‖f‖ := by
    unfold g
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=(F x:Measure Y)) (ae_of_all _ f.norm_coe_le_norm)
  let G := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ (2*‖f‖)
    (BoundedContinuousFunction.dist_le_two_norm' hBound)
  have h : (fun μ : ProbabilityMeasure X ↦ ∫ y,f y ∂(probabilityMeasureComposeKernel K μ:Measure Y))=
      fun μ : ProbabilityMeasure X ↦ ∫ x,G x ∂(μ:Measure X) := by
    funext μ
    exact integral_probabilityMeasureComposeKernel K μ f
  rw [h]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction G

end NHBandPoisson
