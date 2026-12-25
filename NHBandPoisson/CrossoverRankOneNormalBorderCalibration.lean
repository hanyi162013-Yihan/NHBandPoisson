module

public import NHBandPoisson.CrossoverRankOneFiniteNormalMinor
public import NHBandPoisson.CrossoverRankOneRegularSiteEdge
public import NHBandPoisson.GinibreFlatScalarCalibration

/-! The two-normal bordered determinant has precisely the
normalization used by the finite rank-one reference likelihood. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "U" => Unit ⊕ Unit

def crossoverRankOneCanonicalBorder (b y : J → ℝ) (D : Matrix S S ℂ) : Matrix (S ⊕ U) (S ⊕ U) ℂ :=
  let F := crossoverRankOnePhysicalMass b
  let u := crossoverRankOneAngularScalar y
  let v := crossoverRankOnePositiveNormal F
  let z := crossoverRankOneReciprocalNormal F
  let L := crossoverPairedNormalColumns (fun i ↦ u i*v i) (fun i ↦ (z i:ℂ))
  let R := crossoverPairedNormalColumns (fun i ↦ (v i:ℂ)) (fun i ↦ u i*z i)
  Matrix.fromBlocks D R Lᴴ 0

theorem crossoverRankOneCanonicalBorder_det (a : ℂ) (ha : ‖a‖^2<1)
    (b y : J → ℝ) (D : Matrix S S ℂ) (hD : IsUnit D.det) :
    ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
      (crossoverRankOneCanonicalBorder b y D).det =
      (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)*
        (D.det/(ginibreFlatAugmentedSiteEdge (l+1) a).det)*
        crossoverRankOnePhysicalNormalFactor a b y D := by
  let F := crossoverRankOnePhysicalMass b
  let u := crossoverRankOneAngularScalar y
  let v := crossoverRankOnePositiveNormal F
  let z := crossoverRankOneReciprocalNormal F
  let L := crossoverPairedNormalColumns (fun i ↦ u i*v i) (fun i ↦ (z i:ℂ))
  let R := crossoverPairedNormalColumns (fun i ↦ (v i:ℂ)) (fun i ↦ u i*z i)
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  let r := 1-‖a‖^2
  let c := (r:ℂ)⁻¹*(3/2:ℂ)
  let j := (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)
  have hG : G.det≠0 :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a (sub_pos.mpr ha) le_rfl).1.ne_zero
  have hc : c≠0 := mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (sub_pos.mpr ha).ne')) (by norm_num)
  let : Invertible D := ((Matrix.isUnit_iff_isUnit_det D).mpr hD).invertible
  have hDet : (crossoverRankOneCanonicalBorder b y D).det=D.det*(Lᴴ*D⁻¹*R).det := by
    change (Matrix.fromBlocks D R Lᴴ (0:Matrix U U ℂ)).det=_
    rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,zero_sub,Matrix.det_neg]
    simp only [Fintype.card_sum,Fintype.card_unit]
    norm_num
  have hC := ginibreFlatAugmentedSiteEdge_scalar_calibration (l:=l) a ha
  change ((l+1:ℕ):ℂ)^2*G.det*((3/2:ℂ)*(r:ℂ)⁻¹)=(ginibreTangentFourierDeterminant l (‖a‖^2):ℂ) at hC
  rw [hDet,← hC]
  change ((l+1:ℕ):ℂ)^2*j*(D.det*(Lᴴ*D⁻¹*R).det)=
    ((l+1:ℕ):ℂ)^2*G.det*((3/2:ℂ)*(r:ℂ)⁻¹)*(D.det/G.det)*(j*(Lᴴ*D⁻¹*R).det/c)
  rw [mul_comm (3/2:ℂ) (r:ℂ)⁻¹]
  change _=((l+1:ℕ):ℂ)^2*G.det*c*(D.det/G.det)*(j*(Lᴴ*D⁻¹*R).det/c)
  field_simp [hG,hc]

end NHBandPoisson
