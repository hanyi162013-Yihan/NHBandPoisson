module

public import NHBandPoisson.BernoulliFirstSuccess

/-! Successive numbers of failures between successes are independent
and all have the same first-success waiting law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace NHBandPoisson

def binarySuccessGaps (u : ℕ → Bool) (j : ℕ) : ℕ :=
  binaryFirstSuccess ((binaryAfterFirstSuccess^[j]) u)

theorem measurable_binarySuccessGaps : Measurable binarySuccessGaps :=
  Measurable.of_eval fun j ↦ measurable_binaryFirstSuccess.comp (measurable_binaryAfterFirstSuccess.iterate j)

theorem binarySuccessGaps_succ (u : ℕ → Bool) (j : ℕ) :
    binarySuccessGaps u (j + 1) = binarySuccessGaps (binaryAfterFirstSuccess u) j := by
  unfold binarySuccessGaps
  rw [Function.iterate_succ_apply]

theorem map_infinitePi_binarySuccessGaps_prefix {ν : Measure Bool} [IsProbabilityMeasure ν]
    (hν : ν {false} < 1) (n : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
    P.map (fun u (j : Fin n) ↦ binarySuccessGaps u j.val) =
      Measure.pi (fun _ : Fin n ↦ P.map binaryFirstSuccess) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let Q := P.map binaryFirstSuccess
  let F (k : ℕ) (u : ℕ → Bool) (i : Fin k) := binarySuccessGaps u i.val
  have hF (k : ℕ) : Measurable (F k) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply j.val).comp measurable_binarySuccessGaps
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_binaryFirstSuccess.aemeasurable).mpr inferInstance
  change P.map (F n) = Measure.pi (fun _ : Fin n ↦ Q)
  induction n with
  | zero =>
      have : IsProbabilityMeasure (P.map (F 0)) :=
        (Measure.isProbabilityMeasure_map_iff (hF 0).aemeasurable).mpr inferInstance
      apply Measure.ext_of_singleton
      intro f
      have hf : ({f} : Set (Fin 0 → ℕ)) = univ := eq_univ_iff_forall.mpr fun g ↦ Subsingleton.elim _ _
      rw [hf, measure_univ, measure_univ]
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℕ) 0
      apply e.map_measurableEquiv_injective
      rw [Measure.map_map e.measurable (hF (n + 1))]
      have he : e ∘ F (n + 1) =
          Prod.map (id : ℕ → ℕ) (F n) ∘ (fun u ↦ (binaryFirstSuccess u, binaryAfterFirstSuccess u)) := by
        funext u
        apply Prod.ext
        · rfl
        · funext i
          change binarySuccessGaps u (((0 : Fin (n + 1)).succAbove i).val) =
            binarySuccessGaps (binaryAfterFirstSuccess u) i.val
          simpa only [Fin.succAbove_zero, Fin.val_succ] using binarySuccessGaps_succ u i.val
      rw [he, ← Measure.map_map (measurable_id.prodMap (hF n))
        (measurable_binaryFirstSuccess.prodMk measurable_binaryAfterFirstSuccess),
        map_infinitePi_binaryFirstSuccess_afterFirstSuccess hν]
      rw [← Measure.map_prod_map Q P measurable_id (hF n), Measure.map_id, ih]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) 0).map_eq.symm

end NHBandPoisson
