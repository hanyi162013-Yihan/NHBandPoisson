module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! A measurable finite selection samples a prescribed set of
submeasures, preserving their sum as the sampled marginal. -/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Normalize a finite measure of positive mass, with a probability
fallback for zero mass. -/
def normalizeMeasureOr (μ ρ : Measure Ω) : Measure Ω :=
  if ρ univ = 0 then μ else ProbabilityTheory.cond ρ univ

instance {μ ρ : Measure Ω} [IsProbabilityMeasure μ] [IsFiniteMeasure ρ] :
    IsProbabilityMeasure (normalizeMeasureOr μ ρ) := by
  unfold normalizeMeasureOr
  split_ifs with h
  · infer_instance
  · exact cond_isProbabilityMeasure h

theorem smul_normalizeMeasureOr (μ ρ : Measure Ω) [IsFiniteMeasure ρ] :
    ρ univ • normalizeMeasureOr μ ρ = ρ := by
  by_cases h : ρ univ = 0
  · simp only [h,zero_smul]
    exact (measure_univ_eq_zero.mp h).symm
  rw [normalizeMeasureOr,ite_eq_right h,ProbabilityTheory.cond,Measure.restrict_univ,
    smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top ρ _),one_smul]

variable {A T : Type*} [MeasurableSpace A] [MeasurableSpace T] [Fintype T] [MeasurableSingletonClass T]

/-- Sample the normalized component selected by the finite label. -/
def finiteMeasureAllocationKernel (μ : Measure Ω) (ρ : T → Measure Ω)
    {f : A → T} (hf : Measurable f) : Kernel A Ω :=
  Kernel.comap ⟨fun t ↦ normalizeMeasureOr μ (ρ t),measurable_of_countable _⟩ f hf

theorem finiteMeasureAllocationKernel_apply (μ : Measure Ω) (ρ : T → Measure Ω)
    {f : A → T} (hf : Measurable f) (a : A) :
    finiteMeasureAllocationKernel μ ρ hf a = normalizeMeasureOr μ (ρ (f a)) := by
  rw [finiteMeasureAllocationKernel,Kernel.comap_apply]
  rfl

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : T → Measure Ω)
    [∀ t, IsFiniteMeasure (ρ t)] {f : A → T} (hf : Measurable f) :
    IsMarkovKernel (finiteMeasureAllocationKernel μ ρ hf) where
  isProbabilityMeasure a := by rw [finiteMeasureAllocationKernel_apply]; infer_instance

theorem map_snd_compProd_finiteMeasureAllocationKernel (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure A) [IsProbabilityMeasure ν] (ρ : T → Measure Ω) [∀ t, IsFiniteMeasure (ρ t)]
    {f : A → T} (hf : Measurable f) (hMass : ∀ t, ν.map f {t} = ρ t univ)
    (hSum : ∑ t, ρ t = μ) :
    (ν ⊗ₘ finiteMeasureAllocationKernel μ ρ hf).map Prod.snd = μ := by
  ext S hS
  rw [Measure.map_apply measurable_snd hS,Measure.compProd_apply (hS.preimage measurable_snd)]
  have he (a : A) : Prod.mk a ⁻¹' (Prod.snd ⁻¹' S) = S := rfl
  simp_rw [he,finiteMeasureAllocationKernel_apply]
  let G (t : T) := normalizeMeasureOr μ (ρ t) S
  have hG : Measurable G := measurable_of_countable _
  change (∫⁻ a, G (f a) ∂ν) = μ S
  rw [← lintegral_map hG hf,lintegral_fintype]
  calc
    _ = ∑ t, ρ t S := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hMass,mul_comm]
      exact congrArg (fun m : Measure Ω ↦ m S) (smul_normalizeMeasureOr μ (ρ t))
    _ = _ := by rw [← Measure.finsetSum_apply,hSum]

end NHBandPoisson
