module

public import NHBandPoisson.PeriodicFamilyAnchorLaw

/-! Centering at one named maximizing block separates the original
absolute anchor from the centered matrix and all relative anchors. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Classical

namespace NHBandPoisson

variable {I : Type*} [Fintype I] {W L : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

def centerAtFamilyReference (i₀ : I) (p : BandMatrix W L × (I → Fin L)) :
    (BandMatrix W L × RelativeRingAnchors I L i₀) × Fin L :=
  let e := familyAnchorRelativeEquiv (L := L) i₀ p.2
  ((rotateRingBlocks e.2 p.1, e.1), e.2)

theorem measurable_centerAtFamilyReference (i₀ : I) : Measurable (centerAtFamilyReference (W := W) (L := L) i₀) := by
  apply measurable_from_prod_countable_left
  intro a
  change Measurable (fun A : BandMatrix W L ↦ ((rotateRingBlocks (a i₀) A,
    ((familyAnchorRelativeEquiv i₀) a).1), a i₀))
  exact (((measurePreserving_rotateRingBlocks (W := W) (a i₀)).measurable).prodMk
    measurable_const).prodMk measurable_const

def familyRelativeWeightLaw (i₀ : I) (left : I → Bool) (select : I → BandMatrix W L → Index)
    (a : RelativeRingAnchors I L i₀) : Measure (BandMatrix W L × RelativeRingAnchors I L i₀) :=
  ((matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a.val)).map (fun A ↦ (A, a))

def familyCenteredRelativeLaw (i₀ : I) (left : I → Bool) (select : I → BandMatrix W L → Index) :
    Measure (BandMatrix W L × RelativeRingAnchors I L i₀) :=
  (L : ℝ≥0∞) • Measure.sum (familyRelativeWeightLaw i₀ left select)

theorem familyLineAnchorWeight_le_one (left : I → Bool) (select : I → BandMatrix W L → Index)
    (A : BandMatrix W L) (a : I → Fin L) : familyLineAnchorWeight left select A a ≤ 1 := by
  rw [← sum_familyLineAnchorWeight left select A]
  exact Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ a)

instance isFiniteMeasure_familyRelativeWeightLaw (i₀ : I) (left : I → Bool)
    (select : I → BandMatrix W L → Index) (a : RelativeRingAnchors I L i₀) :
    IsFiniteMeasure (familyRelativeWeightLaw i₀ left select a) := by
  have hLe : (matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a.val) ≤ matrixLaw W L := by
    calc
      _ ≤ (matrixLaw W L).withDensity (1 : BandMatrix W L → ℝ≥0∞) :=
        withDensity_mono (ae_of_all _ fun A ↦ familyLineAnchorWeight_le_one left select A a.val)
      _ = _ := withDensity_one
  have : IsFiniteMeasure ((matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a.val)) :=
    isFiniteMeasure_of_le _ hLe
  unfold familyRelativeWeightLaw
  infer_instance

theorem map_weightedFamily_centerAtFamilyReference (i₀ : I) (left : I → Bool)
    {select : I → BandMatrix W L → Index} (hSelect : ∀ i, Measurable (select i))
    (hInv : ∀ i b A, select i (rotateRingBlocks b A) = select i A) (a : I → Fin L) :
    (((matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a)).map
      (fun A ↦ (A, a))).map (centerAtFamilyReference i₀) =
      (familyRelativeWeightLaw i₀ left select ((familyAnchorRelativeEquiv i₀) a).1).prod
        (Measure.dirac (a i₀)) := by
  let b := a i₀
  let d := ((familyAnchorRelativeEquiv i₀) a).1
  let F (A : BandMatrix W L) := (A, a)
  let G (A : BandMatrix W L) := (A, d)
  let H (p : BandMatrix W L × RelativeRingAnchors I L i₀) := (p, b)
  have hF : Measurable F := measurable_id.prodMk measurable_const
  have hG : Measurable G := measurable_id.prodMk measurable_const
  have hH : Measurable H := measurable_id.prodMk measurable_const
  have hT := (measurePreserving_rotateRingBlocks (W := W) b).measurable
  change (((matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a)).map
    F).map (centerAtFamilyReference i₀) = (familyRelativeWeightLaw i₀ left select d).prod (Measure.dirac b)
  rw [Measure.map_map (measurable_centerAtFamilyReference i₀) hF]
  change (((matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a)).map
    ((H ∘ G) ∘ rotateRingBlocks b)) = _
  rw [← Measure.map_map (hH.comp hG) hT, map_familyWeightedMaximizers_rotate left hSelect hInv,
    ← Measure.map_map hH hG]
  exact (Measure.prod_dirac b).symm

theorem map_familyLineAnchorLaw_centerAtFamilyReference (i₀ : I) (left : I → Bool)
    {select : I → BandMatrix W L → Index} (hSelect : ∀ i, Measurable (select i))
    (hInv : ∀ i b A, select i (rotateRingBlocks b A) = select i A) :
    (familyLineAnchorLaw left select).map (centerAtFamilyReference i₀) =
      (familyCenteredRelativeLaw i₀ left select).prod (uniformOn (univ : Set (Fin L))) := by
  let ρ := familyRelativeWeightLaw i₀ left select
  let R (p : RelativeRingAnchors I L i₀ × Fin L) := (ρ p.1).prod (Measure.dirac p.2)
  let e := familyAnchorRelativeEquiv (L := L) i₀
  have hMap : (familyLineAnchorLaw left select).map (centerAtFamilyReference i₀) =
      (Measure.sum ρ).prod (Measure.count : Measure (Fin L)) := by
    rw [familyLineAnchorLaw, Measure.map_sum (measurable_centerAtFamilyReference i₀).aemeasurable]
    simp_rw [map_weightedFamily_centerAtFamilyReference i₀ left hSelect hInv]
    change Measure.sum (R ∘ e) = _
    rw [Measure.sum_comp_equiv, Measure.prod_sum_left, Measure.count]
    simp_rw [Measure.prod_sum_right]
    exact (Measure.sum_sum (fun a b ↦ (ρ a).prod (Measure.dirac b))).symm
  have hUniform : uniformOn (univ : Set (Fin L)) =
      (L : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin L)) := by
    ext C hC
    rw [uniformOn_univ, Fintype.card_fin, Measure.smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  rw [hMap, familyCenteredRelativeLaw, hUniform, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne L) (ENNReal.natCast_ne_top L), one_smul]

theorem isProbabilityMeasure_familyCenteredRelativeLaw (i₀ : I) (left : I → Bool)
    {select : I → BandMatrix W L → Index} (hSelect : ∀ i, Measurable (select i))
    (hInv : ∀ i b A, select i (rotateRingBlocks b A) = select i A) :
    IsProbabilityMeasure (familyCenteredRelativeLaw i₀ left select) := by
  have : Nonempty (Fin L) := ⟨0⟩
  have : IsProbabilityMeasure (familyLineAnchorLaw left select) :=
    isProbabilityMeasure_familyLineAnchorLaw left hSelect
  have hProd : IsProbabilityMeasure
      ((familyCenteredRelativeLaw i₀ left select).prod (uniformOn (univ : Set (Fin L)))) := by
    rw [← map_familyLineAnchorLaw_centerAtFamilyReference i₀ left hSelect hInv]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_centerAtFamilyReference i₀).aemeasurable).mpr inferInstance
  constructor
  have h := hProd.measure_univ
  have hU : uniformOn (univ : Set (Fin L)) (univ : Set (Fin L)) = 1 := measure_univ
  rw [← univ_prod_univ, Measure.prod_prod, hU, mul_one] at h
  exact h

theorem map_familyLineAnchorLaw_invariantRelative_eq_product (i₀ : I) (left : I → Bool)
    {select : I → BandMatrix W L → Index} (hSelect : ∀ i, Measurable (select i))
    (hInv : ∀ i b A, select i (rotateRingBlocks b A) = select i A)
    {X : Type*} [MeasurableSpace X] (F : BandMatrix W L → X)
    (hF : Measurable F) (hFInv : ∀ a A, F (rotateRingBlocks a A) = F A) :
    (familyLineAnchorLaw left select).map
      (fun p ↦ ((F p.1, ((familyAnchorRelativeEquiv i₀) p.2).1), p.2 i₀)) =
      ((familyCenteredRelativeLaw i₀ left select).map (Prod.map F id)).prod
        (uniformOn (univ : Set (Fin L))) := by
  let G : (BandMatrix W L × RelativeRingAnchors I L i₀) × Fin L →
      (X × RelativeRingAnchors I L i₀) × Fin L := Prod.map (Prod.map F id) id
  have hG : Measurable G := (hF.prodMap measurable_id).prodMap measurable_id
  have he : (fun p : BandMatrix W L × (I → Fin L) ↦ ((F p.1, ((familyAnchorRelativeEquiv i₀) p.2).1), p.2 i₀)) =
      G ∘ centerAtFamilyReference i₀ := by
    funext p
    change ((F p.1, ((familyAnchorRelativeEquiv i₀) p.2).1), p.2 i₀) =
      ((F (rotateRingBlocks (p.2 i₀) p.1), ((familyAnchorRelativeEquiv i₀) p.2).1), p.2 i₀)
    rw [hFInv]
  rw [he, ← Measure.map_map hG (measurable_centerAtFamilyReference i₀),
    map_familyLineAnchorLaw_centerAtFamilyReference i₀ left hSelect hInv]
  change ((familyCenteredRelativeLaw i₀ left select).prod (uniformOn (univ : Set (Fin L)))).map
    (Prod.map (Prod.map F id) id) = _
  rw [← Measure.map_prod_map _ _ (hF.prodMap measurable_id) measurable_id, Measure.map_id]

end NHBandPoisson
