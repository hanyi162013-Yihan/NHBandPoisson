module

public import NHBandPoisson.CrossoverCountVectorTransport

/-! Conditional rate perturbation for a vector of independent Poisson variables. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

def crossoverPoissonCountVectorRateKernel
    (a b : I → Ω → ℝ≥0) (ha : ∀ i,Measurable (a i)) (hb : ∀ i,Measurable (b i)) :
    Kernel Ω ((I → ℕ) × (I → ℕ)) :=
  (independentKernelProduct (fun i ↦ crossoverPoissonRateKernel (a i) (b i) (ha i) (hb i))).map
    (fun p ↦ (fun i ↦ (p i).1,fun i ↦ (p i).2))

instance (a b : I → Ω → ℝ≥0) (ha : ∀ i,Measurable (a i)) (hb : ∀ i,Measurable (b i)) :
    IsMarkovKernel (crossoverPoissonCountVectorRateKernel a b ha hb) :=
  Kernel.IsMarkovKernel.map _ Measurable.of_discrete

theorem crossoverPoissonCountVectorRateKernel_spec
    (a b : I → Ω → ℝ≥0) (ha : ∀ i,Measurable (a i)) (hb : ∀ i,Measurable (b i)) (x : Ω) :
    let Γ := crossoverPoissonCountVectorRateKernel a b ha hb x
    Γ.map Prod.fst=poissonCountVectorLaw (fun i ↦ a i x) ∧
    Γ.map Prod.snd=poissonCountVectorLaw (fun i ↦ b i x) ∧
    (∫⁻ p,crossoverCountTransportCost p ∂Γ)≤ENNReal.ofReal (∑ i,|(a i x:ℝ)-(b i x:ℝ)|) := by
  let κ (i : I) := crossoverPoissonRateKernel (a i) (b i) (ha i) (hb i)
  let P := Measure.pi (fun i ↦ κ i x)
  let F (p : I → ℕ × ℕ) := (fun i ↦ (p i).1,fun i ↦ (p i).2)
  have hF : Measurable F := Measurable.of_discrete
  have hEq : crossoverPoissonCountVectorRateKernel a b ha hb x=P.map F := by
    rw [crossoverPoissonCountVectorRateKernel,Kernel.map_apply _ hF]
    exact congrArg (Measure.map F) (Measure.infinitePi_eq_pi _)
  have hκ (i : I) := crossoverPoissonRateKernel_spec (a i) (b i) (ha i) (hb i) x
  haveI : ∀ i : I,SigmaFinite ((κ i x).map Prod.fst) := fun i ↦ by
    have h : (κ i x).map Prod.fst=poissonMeasure (a i x) := (hκ i).1
    rw [h]
    infer_instance
  haveI : ∀ i : I,SigmaFinite ((κ i x).map Prod.snd) := fun i ↦ by
    have h : (κ i x).map Prod.snd=poissonMeasure (b i x) := (hκ i).2.1
    rw [h]
    infer_instance
  simp only [hEq]
  refine ⟨?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hF]
    change P.map (fun p i ↦ (p i).1)=_
    rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]
    exact congrArg Measure.pi (funext fun i ↦ (hκ i).1)
  · rw [Measure.map_map measurable_snd hF]
    change P.map (fun p i ↦ (p i).2)=_
    rw [Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)]
    exact congrArg Measure.pi (funext fun i ↦ (hκ i).2.1)
  let c (p : ℕ × ℕ) := ENNReal.ofReal |(p.1:ℝ)-(p.2:ℝ)|
  have hc : Measurable c := Measurable.of_discrete
  have hC (p : I → ℕ × ℕ) : crossoverCountTransportCost (F p)=∑ i,c (p i) :=
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)
  rw [lintegral_map measurable_crossoverCountTransportCost hF]
  simp_rw [hC]
  have hEval i : Measurable (fun p : I → ℕ × ℕ ↦ c (p i)) := hc.comp (measurable_pi_apply i)
  have hAbs (i : I) : 0≤|(a i x:ℝ)-(b i x:ℝ)| := abs_nonneg _
  rw [lintegral_finsetSum _ (fun i _ ↦ hEval i),ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hAbs i)]
  apply Finset.sum_le_sum
  intro i _
  rw [← lintegral_map hc (measurable_pi_apply i),(measurePreserving_eval (fun i ↦ κ i x) i).map_eq]
  change (∫⁻ p,ENNReal.ofReal |(p.1:ℝ)-(p.2:ℝ)| ∂κ i x)≤_
  rw [← ofReal_integral_eq_lintegral_ofReal (hκ i).2.2.1 (ae_of_all _ (fun _ ↦ abs_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hκ i).2.2.2

end NHBandPoisson
