module

public import NHBandPoisson.FamilyAnchorDirectionVariation
public import NHBandPoisson.PeriodicAnchorSubfamilyLaw

/-! A selected family of anchor directions factors from invariant readouts
of the full sample, with variation controlled by selected-anchor collisions. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L] {I J : Type*} [Fintype I] [Fintype J]
variable {K : Type*} [MeasurableSpace K]

local notation "Index" => Fin (Fintype.card (Site W L))

theorem abs_selectedFamilyAnchorDirections_real_law_sub_prod_le_collision
    (hW : 0 < W) (hL : 4 ≤ L)
    (left : J → Bool) {select : J → BandMatrix W L → Index} (hSelect : ∀ j, Measurable (select j))
    (hInv : ∀ U j A, select j (unitaryBlockConjugation U A) = select j A)
    (left' : I → Bool) {select' : I → BandMatrix W L → Index} (hSelect' : ∀ i, Measurable (select' i))
    (hInv' : ∀ U i A, select' i (unitaryBlockConjugation U A) = select' i A)
    {T : FamilyAnchorInput J W L → FamilyAnchorInput I W L}
    (hT : MeasurePreserving T (familyLineAnchorLaw left select) (familyLineAnchorLaw left' select'))
    (hTInv : ∀ U p, T (unitaryFamilyAnchorInput U p) = unitaryFamilyAnchorInput U (T p))
    {R : FamilyAnchorInput J W L → K} (hR : Measurable R)
    (hRInv : ∀ U p, R (unitaryFamilyAnchorInput U p) = R p)
    {B : Set (K × (I → Fin W → ℝ))} (hB : MeasurableSet B) :
    let μ := familyLineAnchorLaw left select
    let κ := Measure.pi (fun _ : I ↦ sphericalCoordinateShareLaw W)
    |(μ.map (fun p ↦ (R p, familyAnchorCoordinateShares left' select' (T p)))).real B -
      ((μ.map R).prod κ).real B| ≤
      (familyLineAnchorLaw left' select').real (distinctFamilyAnchors (I := I) (W := W) (L := L))ᶜ := by
  intro μ κ
  let ξ := familyLineAnchorLaw left' select'
  let ν := blockUnitaryHaar W L
  let G (p : FamilyAnchorInput J W L × BlockUnitaryFamily W L) := unitaryFamilyAnchorInput p.2 p.1
  let F (p : FamilyAnchorInput J W L × BlockUnitaryFamily W L) :=
    familyAnchorCoordinateShares left' select' (T (G p))
  let Jf (p : FamilyAnchorInput J W L) := (R p, familyAnchorCoordinateShares left' select' (T p))
  let E := distinctFamilyAnchors (I := I) (W := W) (L := L)
  let D := T ⁻¹' E
  have : IsProbabilityMeasure μ := isProbabilityMeasure_familyLineAnchorLaw left hSelect
  have : IsProbabilityMeasure κ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hE : MeasurableSet E := measurableSet_distinctFamilyAnchors
  have hD : MeasurableSet D := hT.measurable hE
  have hG : Measurable G := measurable_unitaryFamilyAnchorInput
  have hShares := (measurable_familyAnchorCoordinateShares left' hSelect').comp hT.measurable
  have hF : Measurable F := hShares.comp hG
  have hJ : Measurable Jf := hR.prodMk hShares
  have hMap : (μ.prod ν).map G = μ := by
    apply map_prod_stateEndomorphism_of_invariant μ ν G hG
    intro U
    exact map_familyLineAnchorLaw_unitaryBlockConjugation U left hSelect (hInv U)
  have hActual := hT.quasiMeasurePreserving.ae (ae_familyLineAnchorLaw_has_positiveBlockVectors hW hL left' hSelect')
  have hSec : ∀ᵐ p ∂μ.restrict D, ν.map (fun U ↦ F (p, U)) = κ := by
    filter_upwards [ae_restrict_mem hD, ae_restrict_of_ae hActual] with p hp hP
    have hFun : (fun U ↦ F (p, U)) =
        (fun U ↦ familyAnchorCoordinateShares left' select' (unitaryFamilyAnchorInput U (T p))) := by
      funext U
      change familyAnchorCoordinateShares left' select' (T (unitaryFamilyAnchorInput U p)) = _
      rw [hTInv]
    rw [hFun]
    exact map_blockUnitaryHaar_familyAnchorCoordinateShares_of_distinct hW left' hInv' (T p) hp hP
  have hEq : μ.map Jf = (μ.prod ν).map (fun p ↦ (R p.1, F p)) := by
    calc
      _ = ((μ.prod ν).map G).map Jf := by rw [hMap]
      _ = _ := by
        rw [Measure.map_map hJ hG]
        congr 1
        funext p
        exact Prod.ext (hRInv p.2 p.1) rfl
  have hMass : μ.real Dᶜ = ξ.real Eᶜ := by
    change μ.real (T ⁻¹' Eᶜ) = _
    rw [← map_measureReal_apply hT.measurable hE.compl, hT.map_eq]
  change |(μ.map Jf).real B - ((μ.map R).prod κ).real B| ≤ ξ.real Eᶜ
  rw [hEq, ← hMass]
  exact abs_real_map_prod_readout_sub_prod_le_bad μ ν κ R hR F hF hD hSec hB

theorem readFullRankAnchorSubfamily_unitary (left : I → Bool) (s : ℝ) (z : ℂ) (r : I → Index)
    (U : BlockUnitaryFamily W L) (p : FullAnchorInput W L) :
    readFullRankAnchorSubfamily left s z r (unitaryFamilyAnchorInput U p) =
      unitaryFamilyAnchorInput U (readFullRankAnchorSubfamily left s z r p) := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  change p.2 (left i, periodicRadialRankLineIndex (left i) s z (r i) (unitaryBlockConjugation U p.1)) =
    p.2 (left i, periodicRadialRankLineIndex (left i) s z (r i) p.1)
  rw [periodicRadialRankLineIndex_unitaryBlockConjugation]

theorem abs_fullAnchorRankDirections_real_law_sub_prod_le_collision
    (hW : 0 < W) (hL : 4 ≤ L) (left : I → Bool) (s : ℝ) (z : ℂ) (r : I → Index)
    (hr : Injective (fun i ↦ (left i, r i))) {R : FullAnchorInput W L → K} (hR : Measurable R)
    (hRInv : ∀ U p, R (unitaryFamilyAnchorInput U p) = R p)
    {B : Set (K × (I → Fin W → ℝ))} (hB : MeasurableSet B) :
    let select i := periodicRadialRankLineIndex (left i) s z (r i)
    let μ := fullOrientedLineAnchorLaw W L
    |(μ.map (fun p ↦ (R p, familyAnchorCoordinateShares left select (readFullRankAnchorSubfamily left s z r p)))).real B -
      ((μ.map R).prod (Measure.pi (fun _ : I ↦ sphericalCoordinateShareLaw W))).real B| ≤
      (familyLineAnchorLaw left select).real (distinctFamilyAnchors (I := I) (W := W) (L := L))ᶜ := by
  apply abs_selectedFamilyAnchorDirections_real_law_sub_prod_le_collision hW hL
    (fun j : OrientedLineLabels W L ↦ j.1) (fun _ ↦ measurable_const) (fun _ _ _ ↦ rfl)
    left (fun i ↦ measurable_periodicRadialRankLineIndex (left i) s z (r i))
    (fun U i A ↦ periodicRadialRankLineIndex_unitaryBlockConjugation (left i) s z (r i) U A)
    ⟨measurable_readFullRankAnchorSubfamily left s z r,
      map_fullOrientedLineAnchorLaw_readFullRankAnchorSubfamily left s z r hr⟩
    (readFullRankAnchorSubfamily_unitary left s z r) hR hRInv hB

end NHBandPoisson
