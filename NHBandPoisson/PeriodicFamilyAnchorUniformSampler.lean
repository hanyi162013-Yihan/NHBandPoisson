module

public import NHBandPoisson.FiniteWeightUniformSampler
public import NHBandPoisson.PeriodicFamilyCenteredLaw

/-! A single independent uniform coordinate realizes the exact
joint maximizing-block sampling law on a finite ring. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal Classical

namespace NHBandPoisson

variable {I : Type*} [Fintype I] {W L : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))
local notation "Assignments" => (I → Fin L)
local notation "Order" => Fin (Fintype.card (I → Fin L))

theorem neZero_card_anchorAssignments : NeZero (Fintype.card (I → Fin L)) :=
  ⟨(Fintype.card_pos_iff.mpr ⟨fun _ ↦ 0⟩).ne'⟩

def familyAnchorRealWeights (left : I → Bool) (select : I → BandMatrix W L → Index)
    (A : BandMatrix W L) (j : Order) : ℝ :=
  (familyLineAnchorWeight left select A ((Fintype.equivFin Assignments).symm j)).toReal

theorem measurable_familyAnchorRealWeights (left : I → Bool) {select : I → BandMatrix W L → Index}
    (hSelect : ∀ i, Measurable (select i)) (j : Order) :
    Measurable (fun A ↦ familyAnchorRealWeights left select A j) :=
  (measurable_familyLineAnchorWeight left hSelect ((Fintype.equivFin Assignments).symm j)).ennreal_toReal

theorem sum_familyAnchorRealWeights (left : I → Bool) (select : I → BandMatrix W L → Index)
    (A : BandMatrix W L) : ∑ j : Order, familyAnchorRealWeights left select A j = 1 := by
  unfold familyAnchorRealWeights
  rw [← ENNReal.toReal_sum (fun j _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
    (familyLineAnchorWeight_le_one left select A ((Fintype.equivFin Assignments).symm j)))]
  have he : (∑ j : Order, familyLineAnchorWeight left select A ((Fintype.equivFin Assignments).symm j)) =
      ∑ a : Assignments, familyLineAnchorWeight left select A a :=
    (Fintype.equivFin Assignments).symm.sum_comp (familyLineAnchorWeight left select A)
  rw [he, sum_familyLineAnchorWeight, ENNReal.toReal_one]

def sampleFamilyLineAnchors (left : I → Bool) (select : I → BandMatrix W L → Index)
    (p : BandMatrix W L × ℝ) : BandMatrix W L × Assignments :=
  let : NeZero (Fintype.card Assignments) := neZero_card_anchorAssignments
  (p.1, (Fintype.equivFin Assignments).symm (sampleFiniteWeightVector (familyAnchorRealWeights left select p.1) p.2))

theorem measurable_sampleFamilyLineAnchors (left : I → Bool) {select : I → BandMatrix W L → Index}
    (hSelect : ∀ i, Measurable (select i)) :
    Measurable (sampleFamilyLineAnchors left select) := by
  let : NeZero (Fintype.card Assignments) := neZero_card_anchorAssignments
  have hS := measurable_sampleFiniteWeightVector (measurable_familyAnchorRealWeights left hSelect)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (sum_familyAnchorRealWeights left select)
  exact measurable_fst.prodMk ((Measurable.of_discrete :
    Measurable (Fintype.equivFin Assignments).symm).comp hS)

theorem map_matrixLaw_prod_uniform_sampleFamilyLineAnchors (left : I → Bool)
    {select : I → BandMatrix W L → Index} (hSelect : ∀ i, Measurable (select i)) :
    ((matrixLaw W L).prod uniformBlockLocationLaw).map (sampleFamilyLineAnchors left select) =
      familyLineAnchorLaw left select := by
  let : NeZero (Fintype.card Assignments) := neZero_card_anchorAssignments
  let e := Fintype.equivFin Assignments
  let f (p : BandMatrix W L × ℝ) := (p.1, sampleFiniteWeightVector (familyAnchorRealWeights left select p.1) p.2)
  let g : BandMatrix W L × Order → BandMatrix W L × Assignments := Prod.map id e.symm
  have hf : Measurable f := measurable_fst.prodMk
    (measurable_sampleFiniteWeightVector (measurable_familyAnchorRealWeights left hSelect)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (sum_familyAnchorRealWeights left select))
  have hg : Measurable g := measurable_id.prodMap Measurable.of_discrete
  change ((matrixLaw W L).prod uniformBlockLocationLaw).map (g ∘ f) = _
  rw [← Measure.map_map hg hf, map_prod_uniformBlockLocationLaw_sampleFiniteWeights
    (matrixLaw W L) (measurable_familyAnchorRealWeights left hSelect) (fun _ _ ↦ ENNReal.toReal_nonneg)
    (sum_familyAnchorRealWeights left select), Measure.map_sum hg.aemeasurable]
  let ρ (a : Assignments) := ((matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a)).map
    (fun A ↦ (A, a))
  have hR (j : Order) :
      (((matrixLaw W L).withDensity (fun A ↦ ENNReal.ofReal (familyAnchorRealWeights left select A j))).map
        (fun A ↦ (A, j))).map g = ρ (e.symm j) := by
    have hJ : Measurable (fun A : BandMatrix W L ↦ (A, j)) := measurable_id.prodMk measurable_const
    rw [Measure.map_map hg hJ]
    have hW : (fun A ↦ ENNReal.ofReal (familyAnchorRealWeights left select A j)) =
        fun A ↦ familyLineAnchorWeight left select A (e.symm j) := by
      funext A
      exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
        (familyLineAnchorWeight_le_one left select A (e.symm j)))
    rw [hW]
    rfl
  simp_rw [hR]
  change Measure.sum (ρ ∘ e.symm) = Measure.sum ρ
  exact Measure.sum_comp_equiv e.symm ρ

theorem map_prod_uniform_lift_familyLineAnchors {S : Type*} [MeasurableSpace S] (P : Measure S)
    {A : S → BandMatrix W L} (hA : Measurable A) (hMap : P.map A = matrixLaw W L)
    (left : I → Bool) {select : I → BandMatrix W L → Index} (hSelect : ∀ i, Measurable (select i)) :
    (P.prod uniformBlockLocationLaw).map (sampleFamilyLineAnchors left select ∘ Prod.map A id) =
      familyLineAnchorLaw left select := by
  rw [← Measure.map_map (measurable_sampleFamilyLineAnchors left hSelect) (hA.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hA measurable_id, hMap, Measure.map_id,
    map_matrixLaw_prod_uniform_sampleFamilyLineAnchors left hSelect]

end NHBandPoisson
