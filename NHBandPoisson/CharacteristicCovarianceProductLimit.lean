module

public import NHBandPoisson.TightProbabilityCharacteristicComparison
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Marginal weak limits and vanishing mixed characteristic covariances
give the product weak limit on separable real Banach spaces. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem isTightMeasureSet_range_of_tendsto_probabilityMeasure {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace E] [SecondCountableTopology E]
    {P : ℕ→ProbabilityMeasure E} {Q : ProbabilityMeasure E} (h : Tendsto P atTop (𝓝 Q)) :
    IsTightMeasureSet (range fun n ↦ (P n : Measure E)) := by
  have hC := h.isCompact_insert_range
  have hK : IsCompact (closure (range P)) := hC.of_isClosed_subset isClosed_closure
    (closure_minimal (subset_insert _ _) hC.isClosed)
  have hSet : {((p : ProbabilityMeasure E) : Measure E) | p∈range P} =
      range (fun n ↦ (P n : Measure E)) := by
    ext μ
    constructor
    · rintro ⟨_,⟨n,rfl⟩,rfl⟩
      exact mem_range_self n
    · rintro ⟨n,rfl⟩
      exact ⟨P n,mem_range_self n,rfl⟩
  exact hSet ▸ isTightMeasureSet_of_isCompact_closure hK

set_option maxHeartbeats 12000000 in
theorem tendsto_probabilityMeasure_prod_of_characteristicCovariance
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [CompleteSpace E] [SecondCountableTopology E] [CompleteSpace F] [SecondCountableTopology F]
    (P : ℕ→ProbabilityMeasure (E×F)) (U : ProbabilityMeasure E) (V : ProbabilityMeasure F)
    (hU : Tendsto (fun n ↦ (P n).map Prod.fst) atTop (𝓝 U))
    (hV : Tendsto (fun n ↦ (P n).map Prod.snd) atTop (𝓝 V))
    (hChar : ∀ f : (E×F)→L[ℝ] ℝ,Tendsto (fun n ↦
      charFunDual (P n : Measure (E×F)) f-
        charFunDual ((P n).map Prod.fst : Measure E) (f.comp (.inl ℝ E F)) *
        charFunDual ((P n).map Prod.snd : Measure F) (f.comp (.inr ℝ E F))) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 (U.prod V)) := by
  let Q n := ((P n).map Prod.fst).prod ((P n).map Prod.snd)
  have hQ : Tendsto Q atTop (𝓝 (U.prod V)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (U,V)).comp (hU.prodMk_nhds hV)
  have hT : IsTightMeasureSet (range fun n ↦ (P n : Measure (E×F))) := by
    apply IsTightMeasureSet.prodMk
    · have h : Measure.fst '' (range fun n ↦ (P n:Measure (E×F))) =
          range (fun n ↦ ((P n).map Prod.fst:Measure E)) := by
        ext μ
        constructor
        · rintro ⟨_,⟨n,rfl⟩,rfl⟩
          exact ⟨n,rfl⟩
        · rintro ⟨n,rfl⟩
          exact ⟨P n,mem_range_self n,rfl⟩
      exact h.symm ▸ isTightMeasureSet_range_of_tendsto_probabilityMeasure hU
    · have h : Measure.snd '' (range fun n ↦ (P n:Measure (E×F))) =
          range (fun n ↦ ((P n).map Prod.snd:Measure F)) := by
        ext μ
        constructor
        · rintro ⟨_,⟨n,rfl⟩,rfl⟩
          exact ⟨n,rfl⟩
        · rintro ⟨n,rfl⟩
          exact ⟨P n,mem_range_self n,rfl⟩
      exact h.symm ▸ isTightMeasureSet_range_of_tendsto_probabilityMeasure hV
  refine tendsto_probabilityMeasure_of_isTight_of_charFunDual_sub_tendsto_zero hT hQ ?_
  intro f
  have hEq (n : ℕ) : (Q n : Measure (E×F)) =
      ((P n).map Prod.fst : Measure E).prod ((P n).map Prod.snd : Measure F) := rfl
  simp_rw [hEq,charFunDual_prod]
  exact tendsto_zero_iff_norm_tendsto_zero.mp (hChar f)

end NHBandPoisson
