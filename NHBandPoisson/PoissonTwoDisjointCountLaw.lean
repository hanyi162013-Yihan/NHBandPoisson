module

public import NHBandPoisson.PlanarPoissonOverlapCovariance

/-! Any two bounded disjoint count observations have independent
Poisson event probabilities. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem real_borelWindowCount_pair_of_disjoint {A B : Set ℂ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) (hDis : Disjoint A B)
    (S T : Set ℕ) :
    law.real {p | borelWindowCount A p ∈ S ∧ borelWindowCount B p ∈ T} =
      (poissonMeasure (volume A).toNNReal).real S * (poissonMeasure (volume B).toNNReal).real T := by
  let D : Fin 2 → Set ℂ := ![A, B]
  have hD (i : Fin 2) : MeasurableSet (D i) := by
    fin_cases i
    · exact hA
    · exact hB
  have hDb (i : Fin 2) : Bornology.IsBounded (D i) := by
    fin_cases i
    · exact hAb
    · exact hBb
  have hDDis (i j : Fin 2) (hij : i ≠ j) : volume (D i ∩ D j) = 0 := by
    fin_cases i <;> fin_cases j <;> (try contradiction)
    · change volume (A ∩ B) = 0
      rw [hDis.inter_eq, measure_empty]
    · change volume (B ∩ A) = 0
      rw [hDis.symm.inter_eq, measure_empty]
  have hInd : (borelWindowCount A) ⟂ᵢ[law] (borelWindowCount B) :=
    (iIndepFun_borelWindowCount_of_disjoint hD hDb hDDis).indepFun (i := 0) (j := 1) (by decide)
  have hI := hInd.measure_inter_preimage_eq_mul (s := S) (t := T) MeasurableSet.of_discrete MeasurableSet.of_discrete
  simp only [measureReal_def]
  change (law ((borelWindowCount A) ⁻¹' S ∩ (borelWindowCount B) ⁻¹' T)).toReal = _
  rw [hI, ENNReal.toReal_mul,
    ← Measure.map_apply (measurable_borelWindowCount hA) (MeasurableSet.of_discrete : MeasurableSet S),
    ← Measure.map_apply (measurable_borelWindowCount hB) (MeasurableSet.of_discrete : MeasurableSet T),
    map_law_borelWindowCount hA hAb, map_law_borelWindowCount hB hBb]

end NHBandPoisson.PlanarPoissonSample
