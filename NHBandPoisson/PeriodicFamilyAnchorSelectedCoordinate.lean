module

public import NHBandPoisson.PeriodicFamilyAnchorMarginal

/-! Reading an anchor at a measurably selected coordinate keeps
the correct joint law with the input matrix. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped Classical

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

theorem selectedLineAnchorLaw_constant (left : Bool) (j : Index) :
    selectedLineAnchorLaw left (fun _ ↦ j) = orientedLineAnchorLaw left j := by
  rw [selectedLineAnchorLaw, Measure.sum_fintype, Finset.sum_eq_single j]
  · have he : (fun _ : BandMatrix W L ↦ j) ⁻¹' {j} = univ := by ext A; simp
    rw [he, preimage_univ, Measure.restrict_univ]
  · intro i _ hi
    have he : (fun _ : BandMatrix W L ↦ j) ⁻¹' {i} = ∅ := by ext A; simp [hi.symm]
    rw [he, preimage_empty, Measure.restrict_empty]
  · simp

theorem map_familyLineAnchorLaw_select_coordinate {I : Type*} [Fintype I] (left : I → Bool)
    {choose : I → BandMatrix W L → Index} (hChoose : ∀ i, Measurable (choose i))
    (b : Bool) (c : Index → I) (hSide : ∀ j, left (c j) = b) (hIndex : ∀ j A, choose (c j) A = j)
    {select : BandMatrix W L → Index} (hSelect : Measurable select) :
    (familyLineAnchorLaw left choose).map (fun p ↦ (p.1, p.2 (c (select p.1)))) =
      selectedLineAnchorLaw b select := by
  let μ := familyLineAnchorLaw left choose
  let g (p : BandMatrix W L × (I → Fin L)) := select p.1
  let h (j : Index) (p : BandMatrix W L × (I → Fin L)) := (p.1, p.2 (c j))
  let f (p : BandMatrix W L × (I → Fin L)) := h (g p) p
  have hg : Measurable g := hSelect.comp measurable_fst
  have hh (j : Index) : Measurable (h j) := measurable_fst.prodMk
    ((measurable_pi_apply (c j)).comp measurable_snd)
  have hf : Measurable f := measurable_selectedReadout hg hh
  have hSum := measure_sum_restrict_preimage_singleton μ hg
  change μ.map f = _
  rw [← hSum, Measure.map_sum hf.aemeasurable, selectedLineAnchorLaw]
  congr 1
  funext j
  let U := select ⁻¹' {j}
  have hU : MeasurableSet U := hSelect (measurableSet_singleton j)
  have hAE : f =ᵐ[μ.restrict (g ⁻¹' {j})] h j := by
    filter_upwards [ae_restrict_mem (hg (measurableSet_singleton j))] with p hp
    have he : g p = j := hp
    change h (g p) p = h j p
    rw [he]
  rw [Measure.map_congr hAE]
  change (μ.restrict ((h j) ⁻¹' (Prod.fst ⁻¹' U))).map (h j) = _
  rw [← Measure.restrict_map (hh j) (measurable_fst hU)]
  change ((familyLineAnchorLaw left choose).map (fun p ↦ (p.1, p.2 (c j)))).restrict
    (Prod.fst ⁻¹' U) = _
  rw [map_familyLineAnchorLaw_coordinate left hChoose, hSide, show choose (c j) = fun _ ↦ j from funext (hIndex j),
    selectedLineAnchorLaw_constant]

end NHBandPoisson
