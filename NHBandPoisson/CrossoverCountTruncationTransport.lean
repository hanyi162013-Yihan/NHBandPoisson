module

public import NHBandPoisson.CrossoverCountVectorTransport
public import NHBandPoisson.IndependentCountVectorMomentError

/-! The transport cost of singleton truncation is exactly the
number of points discarded in multiple-hit windows. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

theorem crossoverCountVectorCost_truncate (k : I → ℕ) :
    crossoverCountVectorCost k (truncateCountVector k)=multipleHitCount (countVectorTotal k:ℝ) := by
  classical
  by_cases h : k∈atMostOneCountSupport I
  · have hN : ¬(2:ℝ)≤(countVectorTotal k:ℝ) :=
      fun hh ↦ (mem_atMostOneCountSupport_compl_iff k).mpr hh h
    simp [truncateCountVector,h,multipleHitCount,hN,crossoverCountVectorCost]
  · have hN : (2:ℝ)≤(countVectorTotal k:ℝ) :=
      (mem_atMostOneCountSupport_compl_iff k).mp h
    simp only [truncateCountVector,ite_eq_right h,multipleHitCount,ite_eq_left hN]
    unfold crossoverCountVectorCost countVectorTotal
    have hK (i : I) : 0≤(k i:ℝ) := Nat.cast_nonneg _
    simp only [Pi.zero_apply,Nat.cast_zero,sub_zero,abs_of_nonneg (hK _),Nat.cast_sum]

def crossoverCountTruncationKernel (μ : Kernel Ω (I → ℕ)) : Kernel Ω ((I → ℕ) × (I → ℕ)) :=
  μ.map (fun k ↦ (k,truncateCountVector k))

instance (μ : Kernel Ω (I → ℕ)) [IsMarkovKernel μ] :
    IsMarkovKernel (crossoverCountTruncationKernel μ) :=
  Kernel.IsMarkovKernel.map _ Measurable.of_discrete

theorem crossoverCountTruncationKernel_spec (μ : Kernel Ω (I → ℕ)) (x : Ω)
    (hI : ∀ i,Integrable (fun k : I → ℕ ↦ (k i:ℝ)) (μ x)) :
    let γ := crossoverCountTruncationKernel μ x
    γ.map Prod.fst=μ x ∧ γ.map Prod.snd=(μ x).map truncateCountVector ∧
    (∫⁻ p,crossoverCountTransportCost p ∂γ)=ENNReal.ofReal (expectedCountVectorMultipleHit (μ x)) := by
  let F (k : I → ℕ) := (k,truncateCountVector k)
  have hF : Measurable F := Measurable.of_discrete
  have hK : crossoverCountTruncationKernel μ x=(μ x).map F := Kernel.map_apply _ hF _
  simp only [hK]
  refine ⟨?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hF]
    exact Measure.map_id
  · exact Measure.map_map measurable_snd hF
  rw [lintegral_map measurable_crossoverCountTransportCost hF]
  change (∫⁻ k,ENNReal.ofReal (crossoverCountVectorCost k (truncateCountVector k)) ∂μ x)=_
  simp_rw [crossoverCountVectorCost_truncate]
  change (∫⁻ k,ENNReal.ofReal (multipleHitCount (countVectorTotal k:ℝ)) ∂μ x)=
    ENNReal.ofReal (∫ k,multipleHitCount (countVectorTotal k:ℝ) ∂μ x)
  have hT : Integrable (fun k : I → ℕ ↦ (countVectorTotal k:ℝ)) (μ x) := by
    simpa only [countVectorTotal,Nat.cast_sum] using integrable_finsetSum Finset.univ (fun i _ ↦ hI i)
  have hB (k : I → ℕ) : 0≤multipleHitCount (countVectorTotal k:ℝ) ∧
      multipleHitCount (countVectorTotal k:ℝ)≤(countVectorTotal k:ℝ) := by
    unfold multipleHitCount
    split_ifs <;> simp only [Nat.cast_nonneg,le_refl,and_self]
  have hM : Integrable (fun k : I → ℕ ↦ multipleHitCount (countVectorTotal k:ℝ)) (μ x) :=
    hT.mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun k ↦ (Real.norm_of_nonneg (hB k).1).trans_le (hB k).2)
  exact (ofReal_integral_eq_lintegral_ofReal hM (ae_of_all _ fun k ↦ (hB k).1)).symm

theorem crossoverSingletonProbability_eq_sum (μ : Kernel Ω (I → ℕ)) [IsMarkovKernel μ] (x : Ω) :
    (crossoverSingletonProbability μ x:ℝ)=∑ i,(μ x).real {unitCountVector i} := by
  classical
  let S := (Finset.univ : Finset I).image unitCountVector
  have hS : (S:Set (I → ℕ))=range unitCountVector := by simp [S]
  change (μ x).real (range unitCountVector)=_
  rw [← hS,← sum_measureReal_singleton S]
  exact Finset.sum_image (fun _ _ _ _ h ↦ unitCountVector_injective h)

end NHBandPoisson
