module

public import NHBandPoisson.CrossoverSchurPinCenteredSpecial
public import NHBandPoisson.CrossoverSchurPinPrecisionTilt
public import NHBandPoisson.CrossoverCanonicalRankTwoPinTail

/-! A dimension-independent estimate for the actual rank-two central
special determinant under its exact pin Gaussian. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder NNReal ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem setLIntegral_canonicalRankTwo_centered_pin {l : ℕ} (hL : 3≤l+1) (x : U[l])
    {W : ℝ} (hW : 0<W) (X : J[l] → M) (Y : J[l] → ComplexUnitary F)
    (S : Set ℂ) (hS : MeasurableSet S) :
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let Q := ginibreGramBlockAmplitude B
    let U := ginibreGramBlockComplement B
    let H : M := !![0,1;0,0]
    let P := ginibreRingPhysicalSchurCost x H
    let C := crossoverSchurPinSpecialMatrix 0 0 Q U X Y
    let g := (4/3:ℝ)*‖C⁻¹‖^2
    IsUnit C.det → g<W →
    (∫⁻ u in S, ENNReal.ofReal (‖ginibreRingSpecialRadialFactor 0 (u • H) Q U X Y‖^2)
      ∂crossoverSchurPinGaussian (W*P)) ≤
        ENNReal.ofReal (‖C.det‖^2*(W/(W-g))) * crossoverSchurPinGaussian ((W-g)*P) S := by
  intro B Q U H P C g hC hg
  obtain ⟨_,_,_,hPrec,hPE,_⟩ := exists_rankTwoPhysicalSchurTriangular_gaussian_with_precision x
  have hP : 0<P := hPrec.trans_eq hPE
  obtain ⟨hCov,hCost⟩ := canonicalRankTwoPin_mean_cost hL x
  have hU : Uᴴ*U=1 := (ginibreCanonicalConeFrame_aligned x).1
  let f (u : ℂ) := ‖ginibreRingSpecialRadialFactor 0 (u • H) Q U X Y‖^2
  have h (u) : f u ≤ ‖C.det‖^2 * Real.exp ((g*P)*‖u‖^2) := by
    have hh := normSq_ginibreRingSpecialRadialFactor_centered_pin_le H Q U X Y hU hCov hC u
    dsimp only at hh
    rw [hCost] at hh
    norm_num only [Nat.cast_ofNat] at hh
    simpa only [show (2:ℝ)*2/3=4/3 by norm_num] using hh
  have hh := setLIntegral_crossoverSchurPinGaussian_quadraticGrowth (mul_pos hW hP)
    (mul_lt_mul_of_pos_right hg hP) (sq_nonneg _) f h S hS
  rw [← sub_mul,mul_div_mul_right _ _ hP.ne'] at hh
  exact hh

theorem setLIntegral_canonicalRankTwo_centered_pin_tail {l : ℕ} (hL : 3≤l+1) (x : U[l])
    {W : ℝ} (hW : 0<W) (X : J[l] → M) (Y : J[l] → ComplexUnitary F) {R : ℝ} (hR : 0≤R) :
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let Q := ginibreGramBlockAmplitude B
    let U := ginibreGramBlockComplement B
    let H : M := !![0,1;0,0]
    let P := ginibreRingPhysicalSchurCost x H
    let C := crossoverSchurPinSpecialMatrix 0 0 Q U X Y
    let g := (4/3:ℝ)*‖C⁻¹‖^2
    IsUnit C.det → g<W →
    (∫⁻ u in {v : ℂ | R<‖v‖}, ENNReal.ofReal (‖ginibreRingSpecialRadialFactor 0 (u • H) Q U X Y‖^2)
      ∂crossoverSchurPinGaussian (W*P)) ≤
        ENNReal.ofReal (‖C.det‖^2*(W/(W-g))*Real.exp (-((W-g)*P)*R^2)) := by
  intro B Q U H P C g hC hg
  obtain ⟨_,_,_,hPrec,hPE,_⟩ := exists_rankTwoPhysicalSchurTriangular_gaussian_with_precision x
  have hP : 0<P := hPrec.trans_eq hPE
  have hh := setLIntegral_canonicalRankTwo_centered_pin hL x hW X Y {v : ℂ | R<‖v‖}
    (measurableSet_lt measurable_const continuous_norm.measurable) hC hg
  rw [crossoverSchurPinGaussian_tail (mul_pos (sub_pos.mpr hg) hP) hR,
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (div_nonneg hW.le (sub_pos.mpr hg).le))] at hh
  exact hh

end NHBandPoisson
