module

public import NHBandPoisson.FamilySelectedAnchorDirectionVariation

/-! Directions read at distinct blocks factor from invariant observations,
even when several of those blocks belong to the same selected eigenline. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L] {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

local notation "Index" => Fin (Fintype.card (Site W L))

def familyBlockCoordinateShares (left : I → Bool) (select : I → BandMatrix W L → Index)
    (line : K → I) (blocks : (I → Fin L) → K → Fin L) (p : FamilyAnchorInput I W L) :
    K → Fin W → ℝ :=
  familyAnchorCoordinateShares (left ∘ line) (select ∘ line) (p.1, blocks p.2)

theorem measurable_familyBlockCoordinateShares (left : I → Bool)
    {select : I → BandMatrix W L → Index} (hSelect : ∀ i, Measurable (select i))
    (line : K → I) (blocks : (I → Fin L) → K → Fin L) :
    Measurable (familyBlockCoordinateShares left select line blocks) := by
  have hB : Measurable blocks := Measurable.of_discrete
  exact (measurable_familyAnchorCoordinateShares (left ∘ line) (fun k ↦ hSelect (line k))).comp
    (measurable_fst.prodMk (hB.comp measurable_snd))

theorem map_blockUnitaryHaar_familyBlockCoordinateShares_of_injective (hW : 0 < W)
    (left : I → Bool) {select : I → BandMatrix W L → Index}
    (hInv : ∀ U i A, select i (unitaryBlockConjugation U A) = select i A)
    (line : K → I) (blocks : (I → Fin L) → K → Fin L) (p : FamilyAnchorInput I W L)
    (ha : Injective (blocks p.2))
    (hp : ∀ i, ∃ v : BandVector W L, (indexedOrientedEigenpair (left i) (select i p.1) p.1).2 =
      lineProjector v ∧ ∀ b, 0 < blockMass v b) :
    (blockUnitaryHaar W L).map (fun U ↦ familyBlockCoordinateShares left select line blocks
      (unitaryFamilyAnchorInput U p)) = Measure.pi (fun _ : K ↦ sphericalCoordinateShareLaw W) :=
  map_blockUnitaryHaar_familyAnchorCoordinateShares_of_distinct hW (left ∘ line)
    (select := select ∘ line) (fun U k A ↦ hInv U (line k) A) (p.1, blocks p.2) ha (fun k ↦ hp (line k))

theorem abs_selectedFamilyBlockDirections_real_law_sub_prod_le_collision
    {Y : Type*} [MeasurableSpace Y] (hW : 0 < W) (hL : 4 ≤ L)
    (left : J → Bool) {select : J → BandMatrix W L → Index} (hSelect : ∀ j, Measurable (select j))
    (hInv : ∀ U j A, select j (unitaryBlockConjugation U A) = select j A)
    (left' : I → Bool) {select' : I → BandMatrix W L → Index} (hSelect' : ∀ i, Measurable (select' i))
    (hInv' : ∀ U i A, select' i (unitaryBlockConjugation U A) = select' i A)
    {T : FamilyAnchorInput J W L → FamilyAnchorInput I W L}
    (hT : MeasurePreserving T (familyLineAnchorLaw left select) (familyLineAnchorLaw left' select'))
    (hTInv : ∀ U p, T (unitaryFamilyAnchorInput U p) = unitaryFamilyAnchorInput U (T p))
    (line : K → I) (blocks : (I → Fin L) → K → Fin L)
    {R : FamilyAnchorInput J W L → Y} (hR : Measurable R)
    (hRInv : ∀ U p, R (unitaryFamilyAnchorInput U p) = R p)
    {B : Set (Y × (K → Fin W → ℝ))} (hB : MeasurableSet B) :
    let μ := familyLineAnchorLaw left select
    let κ := Measure.pi (fun _ : K ↦ sphericalCoordinateShareLaw W)
    |(μ.map (fun p ↦ (R p, familyBlockCoordinateShares left' select' line blocks (T p)))).real B -
      ((μ.map R).prod κ).real B| ≤
      (familyLineAnchorLaw left' select').real {p | ¬Injective (blocks p.2)} := by
  intro μ κ
  let ξ := familyLineAnchorLaw left' select'
  let ν := blockUnitaryHaar W L
  let G (p : FamilyAnchorInput J W L × BlockUnitaryFamily W L) := unitaryFamilyAnchorInput p.2 p.1
  let F (p : FamilyAnchorInput J W L × BlockUnitaryFamily W L) :=
    familyBlockCoordinateShares left' select' line blocks (T (G p))
  let H (p : FamilyAnchorInput J W L) := (R p, familyBlockCoordinateShares left' select' line blocks (T p))
  let E : Set (FamilyAnchorInput I W L) := {p | Injective (blocks p.2)}
  let D := T ⁻¹' E
  have : IsProbabilityMeasure μ := isProbabilityMeasure_familyLineAnchorLaw left hSelect
  have : IsProbabilityMeasure κ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hE : MeasurableSet E :=
    measurable_snd (MeasurableSet.of_discrete : MeasurableSet {a : I → Fin L | Injective (blocks a)})
  have hD : MeasurableSet D := hT.measurable hE
  have hG : Measurable G := measurable_unitaryFamilyAnchorInput
  have hShares := (measurable_familyBlockCoordinateShares left' hSelect' line blocks).comp hT.measurable
  have hF : Measurable F := hShares.comp hG
  have hH : Measurable H := hR.prodMk hShares
  have hMap : (μ.prod ν).map G = μ := by
    apply map_prod_stateEndomorphism_of_invariant μ ν G hG
    intro U
    exact map_familyLineAnchorLaw_unitaryBlockConjugation U left hSelect (hInv U)
  have hActual := hT.quasiMeasurePreserving.ae (ae_familyLineAnchorLaw_has_positiveBlockVectors hW hL left' hSelect')
  have hSec : ∀ᵐ p ∂μ.restrict D, ν.map (fun U ↦ F (p, U)) = κ := by
    filter_upwards [ae_restrict_mem hD, ae_restrict_of_ae hActual] with p hp hP
    have hFun : (fun U ↦ F (p, U)) =
        (fun U ↦ familyBlockCoordinateShares left' select' line blocks (unitaryFamilyAnchorInput U (T p))) := by
      funext U
      change familyBlockCoordinateShares left' select' line blocks (T (unitaryFamilyAnchorInput U p)) = _
      rw [hTInv]
    rw [hFun]
    exact map_blockUnitaryHaar_familyBlockCoordinateShares_of_injective hW left' hInv' line blocks (T p) hp hP
  have hEq : μ.map H = (μ.prod ν).map (fun p ↦ (R p.1, F p)) := by
    calc
      _ = ((μ.prod ν).map G).map H := by rw [hMap]
      _ = _ := by
        rw [Measure.map_map hH hG]
        congr 1
        funext p
        exact Prod.ext (hRInv p.2 p.1) rfl
  have hMass : μ.real Dᶜ = ξ.real Eᶜ := by
    change μ.real (T ⁻¹' Eᶜ) = _
    rw [← map_measureReal_apply hT.measurable hE.compl, hT.map_eq]
  change |(μ.map H).real B - ((μ.map R).prod κ).real B| ≤ ξ.real Eᶜ
  rw [hEq, ← hMass]
  exact abs_real_map_prod_readout_sub_prod_le_bad μ ν κ R hR F hF hD hSec hB

theorem abs_fullAnchorRankBlockDirections_real_law_sub_prod_le_collision
    {Y : Type*} [MeasurableSpace Y] (hW : 0 < W) (hL : 4 ≤ L)
    (left : I → Bool) (s : ℝ) (z : ℂ) (r : I → Index)
    (hr : Injective (fun i ↦ (left i, r i))) (line : K → I) (blocks : (I → Fin L) → K → Fin L)
    {R : FullAnchorInput W L → Y} (hR : Measurable R)
    (hRInv : ∀ U p, R (unitaryFamilyAnchorInput U p) = R p)
    {B : Set (Y × (K → Fin W → ℝ))} (hB : MeasurableSet B) :
    let select i := periodicRadialRankLineIndex (left i) s z (r i)
    let μ := fullOrientedLineAnchorLaw W L
    |(μ.map (fun p ↦ (R p, familyBlockCoordinateShares left select line blocks
      (readFullRankAnchorSubfamily left s z r p)))).real B -
      ((μ.map R).prod (Measure.pi (fun _ : K ↦ sphericalCoordinateShareLaw W))).real B| ≤
      (familyLineAnchorLaw left select).real {p | ¬Injective (blocks p.2)} := by
  apply abs_selectedFamilyBlockDirections_real_law_sub_prod_le_collision hW hL
    (fun j : OrientedLineLabels W L ↦ j.1) (fun _ ↦ measurable_const) (fun _ _ _ ↦ rfl)
    left (fun i ↦ measurable_periodicRadialRankLineIndex (left i) s z (r i))
    (fun U i A ↦ periodicRadialRankLineIndex_unitaryBlockConjugation (left i) s z (r i) U A)
    ⟨measurable_readFullRankAnchorSubfamily left s z r,
      map_fullOrientedLineAnchorLaw_readFullRankAnchorSubfamily left s z r hr⟩
    (readFullRankAnchorSubfamily_unitary left s z r) line blocks hR hRInv hB

end NHBandPoisson
