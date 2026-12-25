module

public import NHBandPoisson.UnitaryAnchorSamplerInvariance
public import NHBandPoisson.DistinctAnchorBlockDirections
public import NHBandPoisson.ConditionalProductVariation

/-! The shapes inside distinct sampled maximizing blocks have the
independent Gaussian direction law up to the anchor collision probability. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped ENNReal Matrix

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

namespace NHBandPoisson

variable {W L : ℕ} {I : Type*} [Fintype I] [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

abbrev FamilyAnchorInput (I : Type*) (W L : ℕ) := BandMatrix W L × (I → Fin L)

abbrev BlockUnitaryFamily (W L : ℕ) := Fin L → ComplexUnitary (Fin W)

def unitaryFamilyAnchorInput (U : BlockUnitaryFamily W L) (p : FamilyAnchorInput I W L) :
    FamilyAnchorInput I W L :=
  (unitaryBlockConjugation U p.1, p.2)

theorem measurable_unitaryFamilyAnchorInput :
    Measurable (fun p : FamilyAnchorInput I W L × BlockUnitaryFamily W L ↦ unitaryFamilyAnchorInput p.2 p.1) :=
  (measurable_unitaryBlockConjugation_joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)

def familyAnchorCoordinateShares (left : I → Bool) (select : I → BandMatrix W L → Index)
    (p : FamilyAnchorInput I W L) (i : I) : Fin W → ℝ :=
  eigenlineCoordinateShares (indexedOrientedEigenpair (left i) (select i p.1) p.1).2 (p.2 i)

theorem measurable_familyAnchorCoordinateShares (left : I → Bool) {select : I → BandMatrix W L → Index}
    (hSelect : ∀ i, Measurable (select i)) :
    Measurable (familyAnchorCoordinateShares left select) := by
  apply Measurable.of_eval
  intro i
  have hP : Measurable (fun A : BandMatrix W L ↦ indexedOrientedEigenpair (left i) (select i A) A) :=
    measurable_selectedReadout (hSelect i) (measurable_indexedOrientedEigenpair (left i))
  have hB : Measurable (fun p : FamilyAnchorInput I W L ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hU (b : Fin L) : Measurable
      (fun p : FamilyAnchorInput I W L ↦ eigenlineCoordinateShares (indexedOrientedEigenpair (left i) (select i p.1) p.1).2 b) :=
    (measurable_pi_apply b).comp (measurable_eigenlineCoordinateShares.comp ((measurable_snd.comp hP).comp measurable_fst))
  exact measurable_selectedReadout hB hU

def HasPositiveOrientedBlockRepresentatives (A : BandMatrix W L) : Prop :=
  ∀ (left : Bool) (j : Index), ∃ v : BandVector W L,
    (indexedOrientedEigenpair left j A).2 = lineProjector v ∧ ∀ b, 0 < blockMass v b

theorem ae_hasPositiveOrientedBlockRepresentatives_of_adjoint
    (μ : Measure (BandMatrix W L)) (hW : 0 < W)
    (hAdj : MeasurePreserving (Matrix.conjTranspose : BandMatrix W L → BandMatrix W L) μ μ)
    (hSep : ∀ᵐ A ∂μ, A.charpoly.Separable)
    (hNZ : ∀ᵐ A ∂μ, ∀ z v, totalMass v = 1 → RightEigenpair A z v → ∀ i, v i ≠ 0) :
    ∀ᵐ A ∂μ, HasPositiveOrientedBlockRepresentatives A := by
  filter_upwards [hSep, hNZ, hAdj.quasiMeasurePreserving.ae hSep, hAdj.quasiMeasurePreserving.ae hNZ]
    with A hS hR hSL hL
  intro left j
  cases left
  · obtain ⟨v, hv, hEig, hP⟩ := orderedRightLine_spec hS j
    exact ⟨v, hP, blockMass_pos_of_coords_ne_zero hW v (hR _ _ hv hEig)⟩
  · obtain ⟨v, hv, hEig, hP⟩ := orderedRightLine_spec hSL j
    exact ⟨v, hP, blockMass_pos_of_coords_ne_zero hW v (hL _ _ hv hEig)⟩

theorem ae_familyLineAnchorLaw_has_positiveBlockVectors (hW : 0 < W) (hL : 4 ≤ L)
    (left : I → Bool) {select : I → BandMatrix W L → Index} (hSelect : ∀ i, Measurable (select i)) :
    ∀ᵐ p ∂familyLineAnchorLaw left select, ∀ i,
      ∃ v : BandVector W L, (indexedOrientedEigenpair (left i) (select i p.1) p.1).2 = lineProjector v ∧
        ∀ b, 0 < blockMass v b := by
  let μ := familyLineAnchorLaw left select
  have hM : MeasurePreserving (Prod.fst : FamilyAnchorInput I W L → BandMatrix W L) μ (matrixLaw W L) :=
    ⟨measurable_fst, map_fst_familyLineAnchorLaw left hSelect⟩
  have hAdj : MeasurePreserving (Matrix.conjTranspose : BandMatrix W L → BandMatrix W L)
      (matrixLaw W L) (matrixLaw W L) := ⟨(continuous_adjoint W L).measurable, matrixLaw_map_adjoint W L⟩
  exact (hM.quasiMeasurePreserving.ae (ae_hasPositiveOrientedBlockRepresentatives_of_adjoint
    (matrixLaw W L) hW hAdj (ae_charpoly_separable hW) (ae_unit_rightEigenpair_coords_ne_zero hW hL))).mono
    (fun A h i ↦ h (left i) (select i A.1))


def distinctFamilyAnchors : Set (FamilyAnchorInput I W L) :=
  {p | Injective p.2}

theorem measurableSet_distinctFamilyAnchors : MeasurableSet (distinctFamilyAnchors (I := I) (W := W) (L := L)) := by
  change MeasurableSet (Prod.snd ⁻¹' {a : I → Fin L | Injective a})
  exact measurable_snd MeasurableSet.of_discrete

theorem map_blockUnitaryHaar_familyAnchorCoordinateShares_of_distinct (hW : 0 < W)
    (left : I → Bool) {select : I → BandMatrix W L → Index}
    (hInv : ∀ U i A, select i (unitaryBlockConjugation U A) = select i A)
    (p : FamilyAnchorInput I W L) (ha : Injective p.2)
    (hp : ∀ i, ∃ v : BandVector W L, (indexedOrientedEigenpair (left i) (select i p.1) p.1).2 =
        lineProjector v ∧ ∀ b, 0 < blockMass v b) :
    (blockUnitaryHaar W L).map (fun U ↦ familyAnchorCoordinateShares left select (unitaryFamilyAnchorInput U p)) =
      Measure.pi (fun _ : I ↦ sphericalCoordinateShareLaw W) := by
  choose v hv hV using hp
  let w (i : I) := normalizedGaussianDirection (fun j : Fin W ↦ v i (p.2 i, j))
  have hWLength (i : I) : directionLengthSq (w i) = 1 := by
    apply directionLengthSq_normalizedGaussianDirection
    intro h
    have hPos : 0 < directionLengthSq (fun j : Fin W ↦ v i (p.2 i, j)) := hV i (p.2 i)
    exact hPos.ne' ((directionLengthSq_eq_zero_iff _).mpr h)
  have hEq (U : BlockUnitaryFamily W L) (i : I) :
      familyAnchorCoordinateShares left select (unitaryFamilyAnchorInput U p) i =
        squaredDirectionShares ((U (p.2 i)).val *ᵥ w i) := by
    change eigenlineCoordinateShares (indexedOrientedEigenpair (left i)
      (select i (unitaryBlockConjugation U p.1)) (unitaryBlockConjugation U p.1)).2 (p.2 i) = _
    rw [hInv, indexedOrientedEigenpair_unitaryBlockConjugation]
    let q := indexedOrientedEigenpair (left i) (select i p.1) p.1
    have hq : q = (q.1, lineProjector (v i)) := Prod.ext rfl (hv i)
    change eigenlineCoordinateShares (unitaryBlockMark U q).2 (p.2 i) = _
    rw [hq]
    exact eigenlineCoordinateShares_unitaryBlockMark_lineProjector U q.1 (v i) (hV i) (p.2 i)
  rw [show (fun U ↦ familyAnchorCoordinateShares left select (unitaryFamilyAnchorInput U p)) =
    (fun U i ↦ squaredDirectionShares ((U (p.2 i)).val *ᵥ w i)) from funext (fun U ↦ funext (hEq U))]
  exact map_blockUnitaryHaar_distinctAnchorShares hW _ ha w hWLength


theorem abs_familyAnchorDirections_real_law_sub_prod_le_collision
    {K : Type*} [MeasurableSpace K] (hW : 0 < W) (hL : 4 ≤ L)
    (left : I → Bool) {select : I → BandMatrix W L → Index} (hSelect : ∀ i, Measurable (select i))
    (hInv : ∀ U i A, select i (unitaryBlockConjugation U A) = select i A)
    (R : FamilyAnchorInput I W L → K) (hR : Measurable R)
    (hRInv : ∀ U p, R (unitaryFamilyAnchorInput U p) = R p)
    {B : Set (K × (I → Fin W → ℝ))} (hB : MeasurableSet B) :
    let μ := familyLineAnchorLaw left select
    let κ := Measure.pi (fun _ : I ↦ sphericalCoordinateShareLaw W)
    |(μ.map (fun p ↦ (R p, familyAnchorCoordinateShares left select p))).real B -
      ((μ.map R).prod κ).real B| ≤ μ.real (distinctFamilyAnchors (I := I) (W := W) (L := L))ᶜ := by
  intro μ κ
  let ν := blockUnitaryHaar W L
  let G (p : FamilyAnchorInput I W L × BlockUnitaryFamily W L) := unitaryFamilyAnchorInput p.2 p.1
  let F (p : FamilyAnchorInput I W L × BlockUnitaryFamily W L) := familyAnchorCoordinateShares left select (G p)
  let J (p : FamilyAnchorInput I W L) := (R p, familyAnchorCoordinateShares left select p)
  let D := distinctFamilyAnchors (I := I) (W := W) (L := L)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_familyLineAnchorLaw left hSelect
  have : IsProbabilityMeasure κ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hD : MeasurableSet D := measurableSet_distinctFamilyAnchors
  have hG : Measurable G := measurable_unitaryFamilyAnchorInput
  have hShares := measurable_familyAnchorCoordinateShares left hSelect
  have hF : Measurable F := hShares.comp hG
  have hJ : Measurable J := hR.prodMk hShares
  have hMap : (μ.prod ν).map G = μ := by
    apply map_prod_stateEndomorphism_of_invariant μ ν G hG
    intro U
    exact map_familyLineAnchorLaw_unitaryBlockConjugation U left hSelect (hInv U)
  have hSec : ∀ᵐ p ∂μ.restrict D, ν.map (fun U ↦ F (p, U)) = κ := by
    filter_upwards [ae_restrict_mem hD, ae_restrict_of_ae (ae_familyLineAnchorLaw_has_positiveBlockVectors hW hL left hSelect)]
      with p hp hP
    exact map_blockUnitaryHaar_familyAnchorCoordinateShares_of_distinct hW left hInv p hp hP
  have hEq : μ.map J = (μ.prod ν).map (fun p ↦ (R p.1, F p)) := by
    calc
      _ = ((μ.prod ν).map G).map J := by rw [hMap]
      _ = _ := by
        rw [Measure.map_map hJ hG]
        congr 1
        funext p
        exact Prod.ext (hRInv p.2 p.1) rfl
  change |(μ.map J).real B - ((μ.map R).prod κ).real B| ≤ μ.real Dᶜ
  rw [hEq]
  exact abs_real_map_prod_readout_sub_prod_le_bad μ ν κ R hR F hF hD hSec hB

end NHBandPoisson
