module

public import NHBandPoisson.FamilySelectedAnchorDirectionVariation
public import NHBandPoisson.PeriodicSampledAnchorVagueLaw

/-! The absolute sampled anchors, the marked spectrum, and the centered
block mass profiles are invariant under independent block-unitary rotations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped Matrix ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

theorem rotateRingBlocks_unitaryBlockConjugation (a : Fin L)
    (U : BlockUnitaryFamily W L) (A : BandMatrix W L) :
    rotateRingBlocks a (unitaryBlockConjugation U A) =
      unitaryBlockConjugation (fun b ↦ U (b + a)) (rotateRingBlocks a A) := by
  let e := ringBlockRotation W a
  let D := diagonalBlockMatrix (fun b ↦ (U b).val)
  let R := diagonalBlockMatrix (fun b ↦ (U (b + a)).val)
  have hD : D.submatrix e e = R := by
    ext i j
    change (if i.1 + a = j.1 + a then (U (i.1 + a)).val i.2 j.2 else 0) =
      if i.1 = j.1 then (U (i.1 + a)).val i.2 j.2 else 0
    simp only [add_right_cancel_iff]
  change (D * A * Dᴴ).submatrix e e = R * A.submatrix e e * Rᴴ
  rw [← hD, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem orderedRightLineBlockProfile_unitaryBlockConjugation
    (U : BlockUnitaryFamily W L) (A : BandMatrix W L) (j : Index) :
    orderedRightLineBlockProfile (unitaryBlockConjugation U A) j =
      orderedRightLineBlockProfile A j := by
  have hC := charpoly_unitaryBlockConjugation U A
  by_cases hA : A.charpoly.Separable
  · have hAU : (unitaryBlockConjugation U A).charpoly.Separable := hC.symm ▸ hA
    rw [orderedRightLineBlockProfile, dite_eq_left hAU, orderedRightLineBlockProfile, dite_eq_left hA]
    apply ProbabilityMeasure.toMeasure_injective
    change (∑ b : Fin L, _ • _) = (∑ b : Fin L, _ • _)
    simp only [orderedRightLine_blockMass_unitaryBlockConjugation]
  · have hAU : ¬ (unitaryBlockConjugation U A).charpoly.Separable := hC.symm ▸ hA
    simp only [orderedRightLineBlockProfile, hA, hAU, dite_false]

theorem periodicProfileMark_unitaryBlockConjugation (left : Bool)
    (U : BlockUnitaryFamily W L) (A : BandMatrix W L) (j : Index) :
    periodicProfileMark left (unitaryBlockConjugation U A) j = periodicProfileMark left A j := by
  unfold periodicProfileMark
  congr 1
  cases left
  · exact orderedRightLineBlockProfile_unitaryBlockConjugation U A j
  · change orderedRightLineBlockProfile (unitaryBlockConjugation U A)ᴴ j =
      orderedRightLineBlockProfile Aᴴ j
    rw [adjoint_unitaryBlockConjugation, orderedRightLineBlockProfile_unitaryBlockConjugation]

theorem periodicRadialRankSelectedCircleProfile_unitary (left : Bool) (s : ℝ) (z : ℂ)
    (r : Index) (U : BlockUnitaryFamily W L) (A : BandMatrix W L) :
    periodicSelectedCircleProfileMark left (periodicRadialRankLineIndex left s z r)
      (unitaryBlockConjugation U A) =
      periodicSelectedCircleProfileMark left (periodicRadialRankLineIndex left s z r) A := by
  unfold periodicSelectedCircleProfileMark
  rw [periodicRadialRankLineIndex_unitaryBlockConjugation, periodicProfileMark_unitaryBlockConjugation]

theorem fullSampledRankObservation_unitary (left : Bool) (s : ℝ) (z : ℂ) (r : Index)
    (U : BlockUnitaryFamily W L) (p : FullAnchorInput W L) :
    fullSampledRankObservation left s z r (unitaryFamilyAnchorInput U p) =
      fullSampledRankObservation left s z r p := by
  let a := (readFullRankAnchor left s z r p).2
  have hAnchor : (readFullRankAnchor left s z r (unitaryFamilyAnchorInput U p)).2 = a := by
    change p.2 (left, periodicRadialRankLineIndex left s z r (unitaryBlockConjugation U p.1)) = _
    rw [periodicRadialRankLineIndex_unitaryBlockConjugation]
    rfl
  have hPoint : (periodicNearestMarkedPoint false left s z (unitaryBlockConjugation U p.1) r.val).1 =
      (periodicNearestMarkedPoint false left s z p.1 r.val).1 := by
    simp only [periodicNearestMarkedPoint_eq_radialRankLineIndex, periodicRadialRankLineIndex_unitaryBlockConjugation,
      periodicLocationPoints_fst_unitaryBlockConjugation]
  change (((periodicNearestMarkedPoint false left s z (unitaryBlockConjugation U p.1) r.val).1,
      blockCoordinate (readFullRankAnchor left s z r (unitaryFamilyAnchorInput U p)).2),
      periodicSelectedCircleProfileMark left (periodicRadialRankLineIndex left s z r)
        (rotateRingBlocks (readFullRankAnchor left s z r (unitaryFamilyAnchorInput U p)).2
          (unitaryBlockConjugation U p.1))) =
    (((periodicNearestMarkedPoint false left s z p.1 r.val).1, blockCoordinate a),
      periodicSelectedCircleProfileMark left (periodicRadialRankLineIndex left s z r) (rotateRingBlocks a p.1))
  rw [hAnchor, hPoint, rotateRingBlocks_unitaryBlockConjugation, periodicRadialRankSelectedCircleProfile_unitary]

theorem periodicSampledAnchorProfileJointObservation_unitary [NeZero (Fintype.card (Site W L))]
    (s : ℝ) (z : ℂ) (U : BlockUnitaryFamily W L) (p : FullAnchorInput W L) :
    periodicSampledAnchorProfileJointObservation s z (unitaryFamilyAnchorInput U p) =
      periodicSampledAnchorProfileJointObservation s z p := by
  apply Prod.ext
  · funext q left
    exact fullSampledRankObservation_unitary left s z (rankIndexWithFallback _ q) U p
  · change periodicSampledAnchorProfileObservation s z (unitaryFamilyAnchorInput U p) =
      periodicSampledAnchorProfileObservation s z p
    unfold periodicSampledAnchorProfileObservation
    simp_rw [fullSampledRankObservation_unitary]

end NHBandPoisson
