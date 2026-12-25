module

public import NHBandPoisson.CrossoverSingletonPoissonKernel
public import NHBandPoisson.CrossoverPoissonRateKernel

/-! Bounds for couplings of independent arrays and their mixtures. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]

theorem crossoverCountVectorCost_nonneg (u v : I → ℕ) : 0≤crossoverCountVectorCost u v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem crossoverCountVectorCost_sum_le (u v : J → I → ℕ) :
    crossoverCountVectorCost (sumCountVectors u) (sumCountVectors v) ≤
      ∑ j,crossoverCountVectorCost (u j) (v j) := by
  unfold crossoverCountVectorCost sumCountVectors
  simp only [Nat.cast_sum,← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans_eq ?_
  exact Finset.sum_comm

def crossoverCountTransportCost (p : (I → ℕ) × (I → ℕ)) : ℝ≥0∞ :=
  ENNReal.ofReal (crossoverCountVectorCost p.1 p.2)

theorem measurable_crossoverCountTransportCost :
    Measurable (crossoverCountTransportCost (I:=I)) := Measurable.of_discrete

/-- Draw from each pair law independently and add the raw counts. -/
def crossoverSumCountCoupling (κ : J → Kernel Ω ((I → ℕ) × (I → ℕ)))
    [∀ j,IsMarkovKernel (κ j)] : Kernel Ω ((I → ℕ) × (I → ℕ)) :=
  (independentKernelProduct κ).map (fun p ↦
    (sumCountVectors (fun j ↦ (p j).1),sumCountVectors (fun j ↦ (p j).2)))

instance (κ : J → Kernel Ω ((I → ℕ) × (I → ℕ))) [∀ j,IsMarkovKernel (κ j)] :
    IsMarkovKernel (crossoverSumCountCoupling κ) :=
  Kernel.IsMarkovKernel.map _ Measurable.of_discrete

theorem crossoverSumCountCoupling_spec (κ : J → Kernel Ω ((I → ℕ) × (I → ℕ)))
    [∀ j,IsMarkovKernel (κ j)] (x : Ω) :
    let Γ := crossoverSumCountCoupling κ x
    Γ.map Prod.fst=(Measure.pi (fun j ↦ (κ j x).map Prod.fst)).map sumCountVectors ∧
    Γ.map Prod.snd=(Measure.pi (fun j ↦ (κ j x).map Prod.snd)).map sumCountVectors ∧
    (∫⁻ p,crossoverCountTransportCost p ∂Γ)≤∑ j,∫⁻ p,crossoverCountTransportCost p ∂κ j x := by
  let P := Measure.pi (fun j ↦ κ j x)
  let F (p : J → (I → ℕ) × (I → ℕ)) :=
    (sumCountVectors (fun j ↦ (p j).1),sumCountVectors (fun j ↦ (p j).2))
  have hF : Measurable F := Measurable.of_discrete
  have hSum : Measurable (sumCountVectors (J:=J) (I:=I)) := Measurable.of_discrete
  have hEq : crossoverSumCountCoupling κ x=P.map F := by
    rw [crossoverSumCountCoupling,Kernel.map_apply _ hF]
    exact congrArg (Measure.map F) (Measure.infinitePi_eq_pi _)
  have hFst : Measurable (Prod.fst : (I → ℕ) × (I → ℕ) → (I → ℕ)) := measurable_fst
  have hSnd : Measurable (Prod.snd : (I → ℕ) × (I → ℕ) → (I → ℕ)) := measurable_snd
  haveI : ∀ j : J,SigmaFinite ((κ j x).map Prod.fst) := fun j ↦ by
    have : IsProbabilityMeasure ((κ j x).map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff hFst.aemeasurable).mpr inferInstance
    infer_instance
  haveI : ∀ j : J,SigmaFinite ((κ j x).map Prod.snd) := fun j ↦ by
    have : IsProbabilityMeasure ((κ j x).map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff hSnd.aemeasurable).mpr inferInstance
    infer_instance
  simp only [hEq]
  refine ⟨?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hF]
    change P.map (sumCountVectors ∘ (fun p j ↦ (p j).1))=_
    rw [← Measure.map_map hSum Measurable.of_discrete]
    exact congrArg (Measure.map sumCountVectors) (Measure.pi_map_pi (μ:=fun j ↦ κ j x) (fun _ ↦ hFst.aemeasurable))
  · rw [Measure.map_map measurable_snd hF]
    change P.map (sumCountVectors ∘ (fun p j ↦ (p j).2))=_
    rw [← Measure.map_map hSum Measurable.of_discrete]
    exact congrArg (Measure.map sumCountVectors) (Measure.pi_map_pi (μ:=fun j ↦ κ j x) (fun _ ↦ hSnd.aemeasurable))
  rw [lintegral_map measurable_crossoverCountTransportCost hF]
  have hEval j : Measurable (fun p : J → (I → ℕ) × (I → ℕ) ↦ crossoverCountTransportCost (p j)) :=
    measurable_crossoverCountTransportCost.comp (measurable_pi_apply j)
  calc
    _ ≤ ∫⁻ p,∑ j,crossoverCountTransportCost (p j) ∂P := by
      refine lintegral_mono fun p ↦ ?_
      change ENNReal.ofReal (crossoverCountVectorCost _ _)≤∑ j,ENNReal.ofReal (crossoverCountVectorCost (p j).1 (p j).2)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ crossoverCountVectorCost_nonneg (p j).1 (p j).2)]
      exact ENNReal.ofReal_le_ofReal (crossoverCountVectorCost_sum_le _ _)
    _ = _ := by
      rw [lintegral_finsetSum _ (fun j _ ↦ hEval j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [← lintegral_map measurable_crossoverCountTransportCost (measurable_pi_apply j),
        (measurePreserving_eval (fun j ↦ κ j x) j).map_eq]

theorem crossoverCountTransportCost_bind (σ : Measure Ω) (κ : Kernel Ω ((I → ℕ) × (I → ℕ)))
    {b : Ω → ℝ≥0∞} (h : ∀ᵐ x ∂σ,(∫⁻ p,crossoverCountTransportCost p ∂κ x)≤b x) :
    (∫⁻ p,crossoverCountTransportCost p ∂σ.bind κ)≤∫⁻ x,b x ∂σ := by
  rw [Measure.lintegral_bind κ.measurable.aemeasurable measurable_crossoverCountTransportCost.aemeasurable]
  exact lintegral_mono_ae h

end NHBandPoisson
