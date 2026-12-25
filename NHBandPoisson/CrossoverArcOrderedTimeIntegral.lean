module

public import NHBandPoisson.CrossoverArcOrderedTimeSimplex

/-! Fubini applies to the chronological simplex with either its first
or its last time as the outer variable. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem crossoverArc_integral_orderedTimeSimplex_split {n : ℕ}
    {a b : ℝ} (hab : a≤b) (lower upper : ℝ→ℝ)
    (e : (ℝ×(Fin n→ℝ)) ≃ᵐ (Fin (n+1)→ℝ))
    (he : MeasurePreserving e volume volume)
    (hS : ∀ x t, e (x,t)∈crossoverArcOrderedTimeSimplex (n+1) a b ↔
        x∈Icc a b ∧ t∈crossoverArcOrderedTimeSimplex n (lower x) (upper x))
    (F : (Fin (n+1)→ℝ)→E) (hF : IntegrableOn F (crossoverArcOrderedTimeSimplex (n+1) a b)) :
    (∫ t in crossoverArcOrderedTimeSimplex (n+1) a b,F t) =
      ∫ x in a..b, ∫ t in crossoverArcOrderedTimeSimplex n (lower x) (upper x),F (e (x,t)) := by
  let A := crossoverArcOrderedTimeSimplex (n+1) a b
  let B := e ⁻¹' A
  let G := F ∘ e
  have hB : MeasurableSet B :=
    e.measurable (measurableSet_crossoverArcOrderedTimeSimplex _ _ _)
  have hG : IntegrableOn G B := (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hF
  have hI : Integrable (B.indicator G)
      ((volume:Measure ℝ).prod (volume:Measure (Fin n→ℝ))) := by
    rw [← Measure.volume_eq_prod]
    exact hG.integrable_indicator hB
  have hFiber (x : ℝ) :
      (∫ t, B.indicator G (x,t)) =
        (Icc a b).indicator
          (fun y ↦ ∫ t in crossoverArcOrderedTimeSimplex n (lower y) (upper y), F (e (y,t))) x := by
    by_cases hx : x∈Icc a b
    · rw [indicator_of_mem hx, ← integral_indicator (measurableSet_crossoverArcOrderedTimeSimplex _ _ _)]
      apply integral_congr_ae
      exact .of_forall fun t ↦ by
        have h : (x,t)∈B ↔ t∈crossoverArcOrderedTimeSimplex n (lower x) (upper x) := by
          change e (x,t)∈A ↔ _
          simp only [A,hS,hx,true_and]
        dsimp only
        by_cases ht : t∈crossoverArcOrderedTimeSimplex n (lower x) (upper x)
        · rw [indicator_of_mem (h.mpr ht),indicator_of_mem ht]
          rfl
        · rw [indicator_of_notMem (fun h' ↦ ht (h.mp h')),indicator_of_notMem ht]
    · rw [indicator_of_notMem hx,← integral_zero]
      apply integral_congr_ae
      exact .of_forall fun t ↦ indicator_of_notMem
        (fun ht : (x,t)∈B ↦ hx ((hS x t).mp ht).1) _
  calc
    _ = ∫ p in B,G p := (he.setIntegral_preimage_emb e.measurableEmbedding F A).symm
    _ = ∫ x, (∫ t,B.indicator G (x,t)) := by
      rw [← integral_indicator hB,Measure.volume_eq_prod]
      exact integral_prod _ hI
    _ = _ := by
      simp_rw [hFiber]
      rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hab]

theorem crossoverArc_integral_orderedTimeSimplex_snoc {n : ℕ}
    {a b : ℝ} (hab : a≤b)
    (F : (Fin (n+1)→ℝ)→E) (hF : IntegrableOn F (crossoverArcOrderedTimeSimplex (n+1) a b)) :
    (∫ t in crossoverArcOrderedTimeSimplex (n+1) a b,F t) =
      ∫ x in a..b, ∫ t in crossoverArcOrderedTimeSimplex n a x,F (Fin.snoc t x) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) (Fin.last n)).symm
  have he : MeasurePreserving e volume volume := (volume_preserving_piFinSuccAbove _ _).symm _
  have hE (x : ℝ) (t : Fin n→ℝ) : e (x,t)=Fin.snoc t x := by
    change Fin.insertNth (α:=fun _ ↦ ℝ) (Fin.last n) x t=_
    simp
  simpa only [hE,id_eq] using crossoverArc_integral_orderedTimeSimplex_split hab (fun _ ↦ a) id e he
    (fun x t ↦ by simpa only [hE,id_eq] using crossoverArcOrderedTimeSimplex_snoc t) F hF

theorem crossoverArc_integral_orderedTimeSimplex_cons {n : ℕ}
    {a b : ℝ} (hab : a≤b)
    (F : (Fin (n+1)→ℝ)→E) (hF : IntegrableOn F (crossoverArcOrderedTimeSimplex (n+1) a b)) :
    (∫ t in crossoverArcOrderedTimeSimplex (n+1) a b,F t) =
      ∫ x in a..b, ∫ t in crossoverArcOrderedTimeSimplex n x b,F (Fin.cons x t) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0).symm
  have he : MeasurePreserving e volume volume := (volume_preserving_piFinSuccAbove _ _).symm _
  have hE (x : ℝ) (t : Fin n→ℝ) : e (x,t)=Fin.cons x t := by
    change Fin.insertNth (α:=fun _ ↦ ℝ) (0:Fin (n+1)) x t=_
    simp
  simpa only [hE,id_eq] using crossoverArc_integral_orderedTimeSimplex_split hab id (fun _ ↦ b) e he
    (fun x t ↦ by simpa only [hE,id_eq] using crossoverArcOrderedTimeSimplex_cons t) F hF

end NHBandPoisson
