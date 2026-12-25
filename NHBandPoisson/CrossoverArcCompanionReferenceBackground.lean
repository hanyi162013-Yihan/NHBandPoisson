module

public import NHBandPoisson.CrossoverArcCompanionRegularProduct
public import NHBandPoisson.CrossoverRankOnePhysicalFreeIntegral
public import NHBandPoisson.CrossoverRankOneSchurIntensity

/-! The centered normalization for the companion agrees with the same
finite Gaussian comparison units as the ordinary rank-one Schur pin. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "K" => X × Fin l

theorem crossoverArcCenteredCompanionReferenceProduct_eq_tangent
    (k : ℕ) (b y : J→ℝ) :
    let D₁ := crossoverRankOneRegularSiteEdge b y 1 0
    let D₀ := ginibreFlatAugmentedSiteEdge (l+1) 0
    crossoverArcCenteredCompanionReferenceProduct k b y=
      (ginibreTangentFourierDeterminant l 0:ℂ)*(D₁.det/D₀.det)*
        crossoverRankOneOrdinaryRadialProduct k 0 y := by
  intro D₁ D₀
  have hFlat : D₀.det≠0 :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0 (δ:=1)
      zero_lt_one (by norm_num)).1.ne_zero
  have hS := crossoverNormalBorderSign_eq_one_of_card_two (K⊕K) (X⊕X)
    (by simp)
  have h := ginibreFlatAugmentedSiteEdge_scalar_calibration (l:=l) (0:ℂ) (by norm_num)
  have hCal : ((l+1:ℕ):ℂ)^2*(3/2:ℂ)*D₀.det=(ginibreTangentFourierDeterminant l 0:ℂ) := by
    dsimp only at h
    simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero,Complex.ofReal_one,
      inv_one,mul_one] at h
    exact (by rw [mul_right_comm] : _ = _).trans h
  unfold crossoverArcCenteredCompanionReferenceProduct
  change ((l+1:ℕ):ℂ)^2*crossoverNormalBorderSign (K⊕K) (X⊕X)*(3/2:ℂ)*D₁.det*
    crossoverRankOneOrdinaryRadialProduct k 0 y=_
  rw [hS,mul_one,← hCal]
  field_simp [hFlat]

theorem crossoverArcCenteredCompanionReferenceProduct_mul_positiveWeight_eq_gaussian
    (k : ℕ) (b y : J→ℝ) :
    let W := (k+1:ℝ)
    let D₁ := crossoverRankOneRegularSiteEdge b y 1 0
    let D₀ := ginibreFlatAugmentedSiteEdge (l+1) 0
    let Z := Complex.exp (((-W*(quadraticRingEnergy 0 b+quadraticRingEnergy 0 y)):ℝ):ℂ)
    let E := Complex.exp ((crossoverRankOnePositiveScalarCorrection 0 W b:ℂ)+
      crossoverRankOneAngularScalarCorrection 0 W y)
    let C := (ginibreTangentFourierDeterminant l 0:ℂ)*(crossoverRankOneRadialCommonFactor k 0)^(l+1)
    (Real.exp (-W*periodicEnergy 0 b):ℂ)*crossoverArcCenteredCompanionReferenceProduct k b y=
      C*Z*E*(D₁.det/D₀.det)*crossoverRankOneRegularRadialRatio k 0 y := by
  intro W D₁ D₀ Z E C
  rw [crossoverArcCenteredCompanionReferenceProduct_eq_tangent]
  have h := crossoverRankOneScalarLikelihood_mul_gaussian_eq_radials k 0 b y
  change (crossoverRankOneRadialCommonFactor k 0)^(l+1)*Z*E*crossoverRankOneRegularRadialRatio k 0 y=
    (Real.exp (-W*periodicEnergy 0 b):ℂ)*crossoverRankOneOrdinaryRadialProduct k 0 y at h
  calc
    _=((Real.exp (-W*periodicEnergy 0 b):ℂ)*crossoverRankOneOrdinaryRadialProduct k 0 y)*
        ((ginibreTangentFourierDeterminant l 0:ℂ)*(D₁.det/D₀.det)) := by ring
    _=_ := by rw [← h]; unfold C; ring

theorem crossoverArcCenteredCompanionReferenceProduct_freeWinding_eq_gaussian
    (k : ℕ) (m : ℤ) (x : (Fin l→ℝ)×(Fin l→ℝ)) :
    let W := (k+1:ℝ)
    let b := crossoverRankOneFreeArray x.1
    let v := crossoverRankOneFreeArray x.2
    let y := crossoverRankOneFreeAngularArray m x
    let D₁ := crossoverRankOneRegularSiteEdge b y 1 0
    let D₀ := ginibreFlatAugmentedSiteEdge (l+1) 0
    let d := (Real.exp (-W*(quadraticRingEnergy 0 b+quadraticRingEnergy 0 v)):ℂ)
    let E := Complex.exp ((crossoverRankOnePositiveScalarCorrection 0 W b:ℂ)+
      crossoverRankOneAngularScalarCorrection 0 W y)
    let C := (ginibreTangentFourierDeterminant l 0:ℂ)*(crossoverRankOneRadialCommonFactor k 0)^(l+1)
    (Real.exp (-W*periodicEnergy 0 b):ℂ)*crossoverArcCenteredCompanionReferenceProduct k b y=
      C*(crossoverRankOneReferenceWindingWeight 0 W (l+1) m:ℂ)*d*E*
        (D₁.det/D₀.det)*crossoverRankOneRegularRadialRatio k 0 y := by
  intro W b v y D₁ D₀ d E C
  have h := crossoverArcCenteredCompanionReferenceProduct_mul_positiveWeight_eq_gaussian k b y
  have hWind : (crossoverRankOneReferenceWindingWeight 0 W (l+1) m:ℂ)*d =
      Complex.exp (((-W*(quadraticRingEnergy 0 b+quadraticRingEnergy 0 y)):ℝ):ℂ) := by
    unfold d
    rw [← Complex.ofReal_mul,← Complex.ofReal_exp]
    exact congrArg Complex.ofReal
      (crossoverRankOneWindingWeight_mul_quadraticFree_eq 0 W m b v (sum_crossoverRankOneFreeArray x.2))
  change _=C*Complex.exp (((-W*(quadraticRingEnergy 0 b+quadraticRingEnergy 0 y)):ℝ):ℂ)*E*
    (D₁.det/D₀.det)*crossoverRankOneRegularRadialRatio k 0 y at h
  rw [mul_assoc C _ d,hWind]
  exact h

theorem crossoverArcCenteredCompanionPrefactor_eq_pi_inv
    (l k : ℕ) (ε : ℂ) (hε : (k+1:ℝ)*(l+1:ℝ)*‖ε‖^2=1) :
    let N := (k+1)*(l+1)
    ‖ε‖^2*(schurFlagReferenceVolumeFactor N 1*
      (((2*Real.pi)⁻¹)^l * (crossoverRankOneSchurConstraintConstant k l 0).toReal *
        crossoverRankOnePhysicalNormalization l k 0))=Real.pi⁻¹ := by
  intro N
  rw [schurFlagReferenceVolumeFactor_mul_crossoverRankOneNormalization zero_lt_one le_rfl l k 0 (by norm_num)]
  have hN : (N:ℝ)=(k+1:ℝ)*(l+1:ℝ) := by unfold N; push_cast; rfl
  rw [← mul_div_assoc,hN,mul_comm _ ((k+1:ℝ)*(l+1:ℝ)),hε,one_div]

end NHBandPoisson
