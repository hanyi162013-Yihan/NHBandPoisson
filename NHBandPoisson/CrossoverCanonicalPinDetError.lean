module

public import NHBandPoisson.CrossoverCanonicalCenteredPin
public import NHBandPoisson.CrossoverSchurPinQuadraticDet
public import NHBandPoisson.CrossoverSchurPinTiltMoment

/-! The full squared special determinant may be frozen at its central
value on fibers with controlled inverse, with a relative first-order
error in inverse bandwidth. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder NNReal ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem lintegral_abs_canonicalRankTwo_centered_pin_det_sub {l : ℕ} (hL : 3≤l+1) (x : U[l])
    {W : ℝ} (hW : 0<W) (X : J[l] → M) (Y : J[l] → ComplexUnitary F) :
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let Q := ginibreGramBlockAmplitude B
    let U := ginibreGramBlockComplement B
    let H : M := !![0,1;0,0]
    let P := ginibreRingPhysicalSchurCost x H
    let C := crossoverSchurPinSpecialMatrix 0 0 Q U X Y
    let g := (4/3:ℝ)*‖C⁻¹‖^2
    IsUnit C.det → g<W →
    (∫⁻ u : ℂ, ENNReal.ofReal |‖ginibreRingSpecialRadialFactor 0 (u • H) Q U X Y‖^2-‖C.det‖^2|
      ∂crossoverSchurPinGaussian (W*P)) ≤
      ENNReal.ofReal (‖C.det‖^2*(2*(Real.exp (1/2)+1))*(g*W/(W-g)^2)) := by
  intro B Q U H P C g hC hg
  obtain ⟨_,_,_,hPrec,hPE,_⟩ := exists_rankTwoPhysicalSchurTriangular_gaussian_with_precision x
  have hP : 0<P := hPrec.trans_eq hPE
  obtain ⟨hCov,hCost⟩ := canonicalRankTwoPin_mean_cost hL x
  have hU : Uᴴ*U=1 := (ginibreCanonicalConeFrame_aligned x).1
  let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U H
  let E (u : ℂ) := crossoverSchurPinDirection (k:=2) (l:=l) D u
  let f (u : ℂ) := |‖ginibreRingSpecialRadialFactor 0 (u • H) Q U X Y‖^2-‖C.det‖^2|
  let K := ‖C.det‖^2*(2*(Real.exp (1/2)+1))
  have hg₀ : 0≤g := mul_nonneg (by norm_num) (sq_nonneg _)
  have hK : 0≤K := by dsimp [K]; positivity
  have hb (u : ℂ) : f u ≤ (K*(g*P))*(‖u‖^2*Real.exp ((g*P)*‖u‖^2)) := by
    have hD := ginibreComplexFrobeniusSq_crossoverSchurPinDirection_le H Q U hU hCov u
    dsimp only at hD
    rw [hCost] at hD
    norm_num only [Nat.cast_ofNat] at hD
    have hE : ginibreComplexFrobeniusSq (C⁻¹*E u) ≤ (g*P)*‖u‖^2 := by
      apply (ginibreComplexFrobeniusSq_mul_le _ _).trans
      apply (mul_le_mul_of_nonneg_left hD (sq_nonneg _)).trans_eq
      dsimp only [g,P]
      ring
    have he := crossoverSchurPinSpecialMatrix_source_add 0 0 H Q U X Y u
    rw [zero_add] at he
    change |‖(crossoverSchurPinSpecialMatrix 0 (u • H) Q U X Y).det‖^2-‖C.det‖^2| ≤ _
    rw [he]
    apply (abs_normSq_det_add_sub_le_of_relative_trace_zero C (E u) hC
      (trace_inv_crossoverSchurPinSpecialMatrix_zero_mul_direction Q U X Y D u hC) (by positivity) hE).trans_eq
    dsimp only [K]
    ring
  have hh := lintegral_crossoverSchurPinGaussian_le_of_quadraticError (mul_pos hW hP)
    (mul_lt_mul_of_pos_right hg hP) (mul_nonneg hK (mul_nonneg hg₀ hP.le)) f hb
  apply hh.trans_eq
  congr 1
  rw [← sub_mul,mul_pow]
  dsimp only [K]
  field_simp [(sub_pos.mpr hg).ne']

end NHBandPoisson
