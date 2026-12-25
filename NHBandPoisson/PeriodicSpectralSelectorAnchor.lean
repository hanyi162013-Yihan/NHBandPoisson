module

public import NHBandPoisson.PeriodicCenteredEigenlineLaw

/-! Exact anchor laws for an eigenline chosen by any measurable,
rotation-invariant index selection. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Classical Matrix

namespace NHBandPoisson

theorem measure_sum_restrict_preimage_singleton {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I] (μ : Measure Ω) {f : Ω → I} (hf : Measurable f) :
    (Measure.sum fun j ↦ μ.restrict (f ⁻¹' {j})) = μ := by
  have hDis : Pairwise (Disjoint on fun j : I ↦ f ⁻¹' {j}) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij ((mem_singleton_iff.mp hi).symm.trans (mem_singleton_iff.mp hj))
  have hAll : (⋃ j : I, f ⁻¹' {j}) = univ := by ext x; simp
  rw [← Measure.restrict_iUnion hDis (fun j ↦ hf (measurableSet_singleton j)), hAll, Measure.restrict_univ]

variable {W L : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

def selectedLineAnchorLaw (left : Bool) (select : BandMatrix W L → Index) :
    Measure (BandMatrix W L × Fin L) :=
  Measure.sum fun j ↦ (orientedLineAnchorLaw left j).restrict (Prod.fst ⁻¹' (select ⁻¹' {j}))

def centeredSelectedEigenlineLaw (left : Bool) (select : BandMatrix W L → Index) :
    Measure (BandMatrix W L) :=
  Measure.sum fun j ↦ (centeredEigenlineLaw left j).restrict (select ⁻¹' {j})

theorem map_fst_selectedLineAnchorLaw (left : Bool) {select : BandMatrix W L → Index}
    (hSelect : Measurable select) : (selectedLineAnchorLaw left select).map Prod.fst = matrixLaw W L := by
  rw [selectedLineAnchorLaw, Measure.map_sum measurable_fst.aemeasurable]
  simp_rw [← Measure.restrict_map measurable_fst (hSelect (measurableSet_singleton _)),
    map_fst_orientedLineAnchorLaw (NeZero.pos L)]
  exact measure_sum_restrict_preimage_singleton _ hSelect

theorem isProbabilityMeasure_selectedLineAnchorLaw (left : Bool) {select : BandMatrix W L → Index}
    (hSelect : Measurable select) : IsProbabilityMeasure (selectedLineAnchorLaw left select) :=
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
    (map_fst_selectedLineAnchorLaw left hSelect ▸ inferInstance)

theorem map_selectedLineAnchorLaw_centerAtRingAnchor (left : Bool) {select : BandMatrix W L → Index}
    (hSelect : Measurable select) (hInv : ∀ a A, select (rotateRingBlocks a A) = select A) :
    (selectedLineAnchorLaw left select).map centerAtRingAnchor =
      (centeredSelectedEigenlineLaw left select).prod (uniformOn (univ : Set (Fin L))) := by
  have : Nonempty (Fin L) := ⟨0⟩
  let U (j : Index) := select ⁻¹' {j}
  let V (j : Index) := U j ×ˢ (univ : Set (Fin L))
  have hV (j : Index) : MeasurableSet (V j) :=
    (hSelect (measurableSet_singleton j)).prod MeasurableSet.univ
  have hPre (j : Index) : centerAtRingAnchor ⁻¹' V j = Prod.fst ⁻¹' U j := by
    ext p
    simp [V, U, centerAtRingAnchor, hInv]
  rw [selectedLineAnchorLaw, centeredSelectedEigenlineLaw, Measure.map_sum measurable_centerAtRingAnchor.aemeasurable,
    Measure.prod_sum_left]
  congr 1
  funext j
  have : IsProbabilityMeasure (centeredEigenlineLaw left j) := isProbabilityMeasure_centeredEigenlineLaw left j
  change ((orientedLineAnchorLaw left j).restrict (Prod.fst ⁻¹' U j)).map centerAtRingAnchor = _
  rw [← hPre, ← Measure.restrict_map measurable_centerAtRingAnchor (hV j),
    map_orientedLineAnchorLaw_centerAtRingAnchor]
  change ((centeredEigenlineLaw left j).prod (uniformOn (univ : Set (Fin L)))).restrict
    (U j ×ˢ (univ : Set (Fin L))) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

theorem map_fst_centerAtRingAnchor_selected (left : Bool) {select : BandMatrix W L → Index}
    (hSelect : Measurable select) (hInv : ∀ a A, select (rotateRingBlocks a A) = select A) :
    (selectedLineAnchorLaw left select).map (Prod.fst ∘ centerAtRingAnchor) =
      centeredSelectedEigenlineLaw left select := by
  have : Nonempty (Fin L) := ⟨0⟩
  rw [← Measure.map_map measurable_fst measurable_centerAtRingAnchor,
    map_selectedLineAnchorLaw_centerAtRingAnchor left hSelect hInv, Measure.map_fst_prod, measure_univ, one_smul]

theorem isProbabilityMeasure_centeredSelectedEigenlineLaw (left : Bool) {select : BandMatrix W L → Index}
    (hSelect : Measurable select) (hInv : ∀ a A, select (rotateRingBlocks a A) = select A) :
    IsProbabilityMeasure (centeredSelectedEigenlineLaw left select) := by
  have : IsProbabilityMeasure (selectedLineAnchorLaw left select) :=
    isProbabilityMeasure_selectedLineAnchorLaw left hSelect
  rw [← map_fst_centerAtRingAnchor_selected left hSelect hInv]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.comp measurable_centerAtRingAnchor).aemeasurable).mpr inferInstance

theorem map_centeredSelectedEigenlineLaw_eq_of_invariant (left : Bool) {select : BandMatrix W L → Index}
    (hSelect : Measurable select) (hInv : ∀ a A, select (rotateRingBlocks a A) = select A)
    {X : Type*} [MeasurableSpace X] (F : BandMatrix W L → X)
    (hF : Measurable F) (hFInv : ∀ a A, F (rotateRingBlocks a A) = F A) :
    (centeredSelectedEigenlineLaw left select).map F = (matrixLaw W L).map F := by
  rw [← map_fst_centerAtRingAnchor_selected left hSelect hInv, ← map_fst_selectedLineAnchorLaw left hSelect,
    Measure.map_map hF (measurable_fst.comp measurable_centerAtRingAnchor), Measure.map_map hF measurable_fst]
  exact congrArg ((selectedLineAnchorLaw left select).map) (funext fun p ↦ hFInv p.2 p.1)

theorem map_selectedLineAnchorLaw_eq_product (left : Bool) {select : BandMatrix W L → Index}
    (hSelect : Measurable select) (hInv : ∀ a A, select (rotateRingBlocks a A) = select A)
    {X : Type*} [MeasurableSpace X] (F : BandMatrix W L → X)
    (hF : Measurable F) (hFInv : ∀ a A, F (rotateRingBlocks a A) = F A) :
    (selectedLineAnchorLaw left select).map (fun p ↦ (F p.1, p.2)) =
      ((matrixLaw W L).map F).prod (uniformOn (univ : Set (Fin L))) := by
  have : Nonempty (Fin L) := ⟨0⟩
  let G : BandMatrix W L × Fin L → X × Fin L := fun p ↦ (F p.1, p.2)
  have hG : Measurable G := (hF.comp measurable_fst).prodMk measurable_snd
  have he : G ∘ centerAtRingAnchor = G := by
    funext p
    exact Prod.ext (hFInv p.2 p.1) rfl
  change (selectedLineAnchorLaw left select).map G = _
  rw [← he, ← Measure.map_map hG measurable_centerAtRingAnchor,
    map_selectedLineAnchorLaw_centerAtRingAnchor left hSelect hInv]
  change ((centeredSelectedEigenlineLaw left select).prod (uniformOn (univ : Set (Fin L)))).map
    (Prod.map F id) = _
  rw [← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id,
    map_centeredSelectedEigenlineLaw_eq_of_invariant left hSelect hInv F hF hFInv]

theorem ae_centeredSelectedEigenlineLaw_actualEigenline (hW : 0 < W) (left : Bool)
    {select : BandMatrix W L → Index} (hSelect : Measurable select) :
    ∀ᵐ A ∂centeredSelectedEigenlineLaw left select,
      let B := if left then Aᴴ else A
      ∃ v : BandVector W L, totalMass v = 1 ∧ RightEigenpair B (orderedEigenvalues B (select A)) v ∧
        orderedRightLine B (select A) = lineProjector v ∧ IsBlockMassMaximizer (blockMass v) 0 := by
  rw [centeredSelectedEigenlineLaw, Measure.ae_sum_iff]
  intro j
  filter_upwards [ae_restrict_mem (hSelect (measurableSet_singleton j)),
    ae_restrict_of_ae (ae_centeredEigenlineLaw_actualEigenline hW left j)] with A hJ hA
  have he : select A = j := hJ
  simpa only [he] using hA

end NHBandPoisson
