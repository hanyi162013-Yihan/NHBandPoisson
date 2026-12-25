module

public import NHBandPoisson.CrossoverSchurPinCenteredFloor
public import NHBandPoisson.CrossoverCanonicalPinDetError

/-! An unconditional-in-the-fiber freezing estimate for the central
rank-two special determinant. The error is measured against the
product of the floored squared singular values of the two central
off-diagonal blocks. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder NNReal ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem canonicalRankTwo_centered_pin_floor_bounds {l : ℕ} (hL : 3≤l+1) (x : U[l])
    {W η : ℝ} (hW : 0<W) (hη : 0<η) (X : J[l] → M) (Y : J[l] → ComplexUnitary F) :
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let Q := ginibreGramBlockAmplitude B
    let U := ginibreGramBlockComplement B
    let H : M := !![0,1;0,0]
    let P := ginibreRingPhysicalSchurCost x H
    let C := crossoverSchurPinSpecialMatrix 0 0 Q U X Y
    let G := crossoverSchurPinBlockProduct C η
    let g := (4/3:ℝ)*η⁻¹^2
    let f (u : ℂ) := ‖ginibreRingSpecialRadialFactor 0 (u • H) Q U X Y‖^2
    g<W →
    (∀ S : Set ℂ, MeasurableSet S → (∫⁻ u in S, ENNReal.ofReal (f u) ∂crossoverSchurPinGaussian (W*P)) ≤
      ENNReal.ofReal (G*(W/(W-g))) * crossoverSchurPinGaussian ((W-g)*P) S) ∧
    (∫⁻ u : ℂ, ENNReal.ofReal |f u-‖C.det‖^2| ∂crossoverSchurPinGaussian (W*P)) ≤
      ENNReal.ofReal (G*(2*(Real.exp (1/2)+1))*(g*W/(W-g)^2)) := by
  intro B Q U H P C G g f hg
  obtain ⟨_,_,_,hPrec,hPE,_⟩ := exists_rankTwoPhysicalSchurTriangular_gaussian_with_precision x
  have hP : 0<P := hPrec.trans_eq hPE
  have hG := (crossoverSchurPinBlockProduct_pos C hη).le
  obtain ⟨hCov,hCost⟩ := canonicalRankTwoPin_mean_cost hL x
  have hU : Uᴴ*U=1 := (ginibreCanonicalConeFrame_aligned x).1
  let K := 2*(Real.exp (1/2)+1)
  have hg₀ : 0≤g := by dsimp [g]; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have h (u : ℂ) : f u ≤ G*Real.exp ((g*P)*‖u‖^2) ∧
      |f u-‖C.det‖^2| ≤ G*(K*((g*P)*‖u‖^2)*Real.exp ((g*P)*‖u‖^2)) := by
    have hh := normSq_and_error_ginibreRingSpecialRadialFactor_centered_floor H Q U X Y hU hCov hη u
    dsimp only at hh
    rw [hCost] at hh
    norm_num only [Nat.cast_ofNat] at hh
    simpa only [show (2:ℝ)*2/3=4/3 by norm_num] using hh
  constructor
  · intro S hS
    have hh := setLIntegral_crossoverSchurPinGaussian_quadraticGrowth (mul_pos hW hP)
      (mul_lt_mul_of_pos_right hg hP) hG f (fun u ↦ (h u).1) S hS
    simpa only [← sub_mul,mul_div_mul_right _ _ hP.ne'] using hh
  · have hh := lintegral_crossoverSchurPinGaussian_le_of_quadraticError (mul_pos hW hP)
      (mul_lt_mul_of_pos_right hg hP) (mul_nonneg (mul_nonneg hG hK) (mul_nonneg hg₀ hP.le))
      (fun u ↦ |f u-‖C.det‖^2|) (fun u ↦ (h u).2.trans_eq (by ring))
    apply hh.trans_eq
    congr 1
    rw [← sub_mul,mul_pow]
    dsimp only [K,G]
    field_simp [(sub_pos.mpr hg).ne']

end NHBandPoisson
