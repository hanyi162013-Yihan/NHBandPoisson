module

public import NHBandPoisson.PeriodicFamilyCenteredLaw

/-! Forgetting the other sampled maximizing blocks gives the
original one-eigenline anchor law exactly. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal Classical

namespace NHBandPoisson

variable {I : Type*} [Fintype I] {W L : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

theorem sum_familyLineAnchorWeight_on_coordinate (left : I → Bool)
    (select : I → BandMatrix W L → Index) (A : BandMatrix W L) (i : I) (C : Set (Fin L)) :
    (∑ a : I → Fin L, if a i ∈ C then familyLineAnchorWeight left select A a else 0) =
      ∑ b : Fin L, if b ∈ C then orientedLineMaximizerWeight (left i) A (select i A) b else 0 := by
  let w (j : I) (b : Fin L) := orientedLineMaximizerWeight (left j) A (select j A) b
  let g (j : I) (b : Fin L) : ℝ≥0∞ := if j = i then (if b ∈ C then 1 else 0) else 1
  calc
    _ = ∑ a : I → Fin L, ∏ j, g j (a j) * w j (a j) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.prod_mul_distrib, show (∏ j, g j (a j)) = (if a i ∈ C then 1 else 0) from
        Fintype.prod_ite_eq' i (fun j ↦ if a j ∈ C then 1 else 0)]
      by_cases h : a i ∈ C <;> simp [h, familyLineAnchorWeight, w]
    _ = ∏ j, ∑ b, g j b * w j b :=
      (Fintype.prod_sum (κ := fun _ : I ↦ Fin L) (fun j b ↦ g j b * w j b)).symm
    _ = ∏ j, if j = i then (∑ b : Fin L, if b ∈ C then w j b else 0) else 1 := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i
      · rw [ite_eq_left h]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b ∈ C <;> simp [g, h, hb]
      · simp only [g, h, ite_false, one_mul, w, sum_orientedLineMaximizerWeight (NeZero.pos L)]
    _ = _ := Fintype.prod_ite_eq' i (fun j ↦ ∑ b : Fin L, if b ∈ C then w j b else 0)

theorem selectedLineAnchorLaw_prod_apply_integral (left : Bool) {select : BandMatrix W L → Index}
    (hSelect : Measurable select) {U : Set (BandMatrix W L)} (hU : MeasurableSet U) (C : Set (Fin L)) :
    selectedLineAnchorLaw left select (U ×ˢ C) =
      ∫⁻ A in U, (∑ b : Fin L, if b ∈ C then orientedLineMaximizerWeight left A (select A) b else 0) ∂matrixLaw W L := by
  let B (j : Index) := select ⁻¹' {j}
  let w (j : Index) (b : Fin L) (A : BandMatrix W L) := orientedLineMaximizerWeight left A j b
  let g (j : Index) (A : BandMatrix W L) := ∑ b : Fin L, if b ∈ C then w j b A else 0
  have hC : MeasurableSet C := C.to_countable.measurableSet
  have hB (j : Index) : MeasurableSet (B j) := hSelect (measurableSet_singleton j)
  have hW (j : Index) (b : Fin L) : Measurable (fun A ↦ if b ∈ C then w j b A else 0) := by
    by_cases hb : b ∈ C
    · simpa only [hb, ite_true] using measurable_orientedLineMaximizerWeight left j b
    · simp [hb]
  have hg (j : Index) : Measurable (g j) := Finset.measurable_fun_sum _ (fun b _ ↦ hW j b)
  have hTerm (j : Index) :
      ((orientedLineAnchorLaw left j).restrict (Prod.fst ⁻¹' B j)) (U ×ˢ C) =
        ∫⁻ A in U, (B j).indicator (g j) A ∂matrixLaw W L := by
    rw [Measure.restrict_apply (hU.prod hC),
      show (U ×ˢ C) ∩ Prod.fst ⁻¹' B j = (B j ∩ U) ×ˢ C by
        ext p
        simp only [mem_inter_iff, mem_prod, mem_preimage]
        exact ⟨fun h ↦ ⟨⟨h.2, h.1.1⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.2, h.2⟩, h.1.1⟩⟩,
      orientedLineAnchorLaw_prod_apply left j ((hB j).inter hU), setLIntegral_indicator (hB j),
      show g j = (fun A ↦ ∑ b, if b ∈ C then w j b A else 0) from rfl,
      lintegral_finsetSum _ (fun b _ ↦ hW j b)]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ∈ C <;> simp [hb, w]
  rw [selectedLineAnchorLaw, Measure.sum_apply _ (hU.prod hC), tsum_fintype]
  change (∑ j : Index, ((orientedLineAnchorLaw left j).restrict (Prod.fst ⁻¹' B j)) (U ×ˢ C)) = _
  simp_rw [hTerm]
  rw [← lintegral_finsetSum _ (fun j _ ↦ (hg j).indicator (hB j))]
  apply setLIntegral_congr_fun hU
  intro A _
  change (∑ j : Index, (B j).indicator (g j) A) = g (select A) A
  rw [Finset.sum_eq_single (select A)]
  · simp [B, g, w]
  · intro j _ hj
    simp [B, hj.symm]
  · simp

theorem map_familyLineAnchorLaw_coordinate (left : I → Bool)
    {select : I → BandMatrix W L → Index} (hSelect : ∀ i, Measurable (select i)) (i : I) :
    (familyLineAnchorLaw left select).map (fun p ↦ (p.1, p.2 i)) =
      selectedLineAnchorLaw (left i) (select i) := by
  have : IsProbabilityMeasure (familyLineAnchorLaw left select) :=
    isProbabilityMeasure_familyLineAnchorLaw left hSelect
  let F (p : BandMatrix W L × (I → Fin L)) := (p.1, p.2 i)
  have hF : Measurable F := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have : IsFiniteMeasure ((familyLineAnchorLaw left select).map F) := inferInstance
  apply Measure.ext_prod
  intro U C hU hC
  rw [Measure.map_apply hF (hU.prod hC), familyLineAnchorLaw, Measure.sum_apply _ (hF (hU.prod hC)),
    tsum_fintype, selectedLineAnchorLaw_prod_apply_integral (left i) (hSelect i) hU]
  have hTerm (a : I → Fin L) :
      (((matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a)).map
        (fun A ↦ (A, a))) (F ⁻¹' (U ×ˢ C)) =
        ∫⁻ A in U, (if a i ∈ C then familyLineAnchorWeight left select A a else 0) ∂matrixLaw W L := by
    have hA : Measurable (fun A : BandMatrix W L ↦ (A, a)) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hA (hF (hU.prod hC))]
    by_cases h : a i ∈ C
    · rw [show (fun A : BandMatrix W L ↦ (A, a)) ⁻¹' (F ⁻¹' (U ×ˢ C)) = U by ext A; simp [F, h],
        withDensity_apply _ hU]
      simp only [h, ite_true]
    · rw [show (fun A : BandMatrix W L ↦ (A, a)) ⁻¹' (F ⁻¹' (U ×ˢ C)) = ∅ by ext A; simp [F, h],
        measure_empty]
      simp [h]
  simp_rw [hTerm]
  rw [← lintegral_finsetSum _ (fun a _ ↦ by
    by_cases h : a i ∈ C
    · simpa only [h, ite_true] using measurable_familyLineAnchorWeight left hSelect a
    · simp [h])]
  simp_rw [sum_familyLineAnchorWeight_on_coordinate]

theorem map_familyLineAnchorLaw_centeredMatrix_coordinate (left : I → Bool) (i : I)
    {select : I → BandMatrix W L → Index} (hSelect : ∀ j, Measurable (select j))
    (hInv : ∀ b A, select i (rotateRingBlocks b A) = select i A) :
    (familyLineAnchorLaw left select).map (fun p ↦ rotateRingBlocks (p.2 i) p.1) =
      centeredSelectedEigenlineLaw (left i) (select i) := by
  let F (p : BandMatrix W L × (I → Fin L)) := (p.1, p.2 i)
  have hF : Measurable F := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  change (familyLineAnchorLaw left select).map ((Prod.fst ∘ centerAtRingAnchor) ∘ F) = _
  rw [← Measure.map_map (measurable_fst.comp measurable_centerAtRingAnchor) hF,
    map_familyLineAnchorLaw_coordinate left hSelect i,
    map_fst_centerAtRingAnchor_selected (left i) (hSelect i) hInv]

end NHBandPoisson
