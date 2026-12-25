module

public import NHBandPoisson.CrossoverArcChronologicalCut

/-! The exterior time can be integrated after the common interior tuple
for either chronological cut. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "Y[" n "]" => (Fin (2*n+1)→ℝ)
local notation "V[" n "]" => (Fin (2*(n+1))→ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem crossoverArc_integral_cut_fibre {n : ℕ} (reverse : Bool) (d : ℝ)
    (lo hi : Y[n]→ℝ) (e : (ℝ×Y[n]) ≃ᵐ V[n])
    (he : MeasurePreserving e volume volume)
    (hFib : ∀ t y, e (y,t)∈crossoverArcChronologicalCut n reverse d ↔
      t∈crossoverArcOrderedTimeSimplex (2*n+1) 0 d ∧ y∈Icc (lo t) (hi t))
    (F : V[n]→E) (hF : IntegrableOn F (crossoverArcChronologicalCut n reverse d)) :
    (∫ u in crossoverArcChronologicalCut n reverse d,F u) =
      ∫ t in crossoverArcOrderedTimeSimplex (2*n+1) 0 d,
        ∫ y in Icc (lo t) (hi t),F (e (y,t)) := by
  let A := crossoverArcChronologicalCut n reverse d
  let B := e ⁻¹' A
  let S := crossoverArcOrderedTimeSimplex (2*n+1) 0 d
  let G := F ∘ e
  have hB : MeasurableSet B := e.measurable (measurableSet_crossoverArcChronologicalCut _ _ _)
  have hG : IntegrableOn G B := (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hF
  have hI : Integrable (B.indicator G) ((volume:Measure ℝ).prod (volume:Measure Y[n])) := by
    rw [← Measure.volume_eq_prod]
    exact hG.integrable_indicator hB
  have hPoint (t : Y[n]) :
      (∫ y, B.indicator G (y,t))=
        S.indicator (fun u ↦ ∫ y in Icc (lo u) (hi u),F (e (y,u))) t := by
    by_cases ht : t∈S
    · rw [indicator_of_mem ht,← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact .of_forall fun y ↦ by
        dsimp only
        have h : (y,t)∈B ↔ y∈Icc (lo t) (hi t) := by
          change e (y,t)∈A ↔ _
          rw [hFib t y]
          exact and_iff_right ht
        by_cases hy : y∈Icc (lo t) (hi t)
        · rw [indicator_of_mem (h.mpr hy),indicator_of_mem hy]
          rfl
        · rw [indicator_of_notMem (fun h' ↦ hy (h.mp h')),indicator_of_notMem hy]
    · rw [indicator_of_notMem ht,← integral_zero]
      apply integral_congr_ae
      exact .of_forall fun y ↦ indicator_of_notMem
        (fun hy : (y,t)∈B ↦ ht ((hFib t y).mp hy).1) _
  calc
    _ = ∫ p in B,G p := (he.setIntegral_preimage_emb e.measurableEmbedding F A).symm
    _ = ∫ t,∫ y,B.indicator G (y,t) := by
      rw [← integral_indicator hB,Measure.volume_eq_prod]
      exact integral_prod_symm _ hI
    _ = _ := by
      simp_rw [hPoint]
      exact integral_indicator (measurableSet_crossoverArcOrderedTimeSimplex _ _ _)

theorem crossoverArc_integral_chronologicalCut_snoc {n : ℕ} (d : ℝ)
    (F : V[n]→E) (hF : IntegrableOn F (crossoverArcChronologicalCut n false d)) :
    (∫ u in crossoverArcChronologicalCut n false d,F u) =
      ∫ t in crossoverArcOrderedTimeSimplex (2*n+1) 0 d,
        ∫ y in Icc (t (Fin.last (2*n))) 1,F (Fin.snoc t y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2*n+1+1) ↦ ℝ)
    (Fin.last (2*n+1))).symm
  have he : MeasurePreserving e volume volume := (volume_preserving_piFinSuccAbove _ _).symm _
  have hE (t : Y[n]) (y : ℝ) : e (y,t)=Fin.snoc t y := by
    change Fin.insertNth (α:=fun _ ↦ ℝ) (Fin.last (2*n+1)) y t=_
    simp
  simpa only [hE] using crossoverArc_integral_cut_fibre false d
    (fun t ↦ t (Fin.last (2*n))) (fun _ ↦ 1) e he
    (fun t y ↦ by simpa only [hE] using crossoverArcChronologicalCut_snoc n d t y) F hF

theorem crossoverArc_integral_chronologicalCut_cons {n : ℕ} {d : ℝ} (hd : d≤1)
    (F : V[n]→E) (hF : IntegrableOn F (crossoverArcChronologicalCut n true d)) :
    (∫ u in crossoverArcChronologicalCut n true d,F u) =
      ∫ t in crossoverArcOrderedTimeSimplex (2*n+1) 0 d,
        ∫ y in Icc 0 (t 0),F (Fin.cons y t) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2*n+1+1) ↦ ℝ) 0).symm
  have he : MeasurePreserving e volume volume := (volume_preserving_piFinSuccAbove _ _).symm _
  have hE (t : Y[n]) (y : ℝ) : e (y,t)=Fin.cons y t := by
    change Fin.insertNth (α:=fun _ ↦ ℝ) (0:Fin (2*n+1+1)) y t=_
    simp
  simpa only [hE] using crossoverArc_integral_cut_fibre true d
    (fun _ ↦ 0) (fun t ↦ t 0) e he
    (fun t y ↦ by simpa only [hE] using crossoverArcChronologicalCut_cons n hd t y) F hF

end NHBandPoisson
