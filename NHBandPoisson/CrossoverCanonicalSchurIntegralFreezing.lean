module

public import NHBandPoisson.CrossoverCanonicalMarkedPinError

/-! Freezing the determinant at the exact translated Gaussian center
in the canonical shifted Schur integral. This retains its Fourier
normalizer and its physical triangular weight. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem exists_ginibreCanonicalShiftedSchurIntegral_rankTwo_freezing {l : ℕ} (hL : 3≤l+1) (x : U[l]) :
    ∃ (α β : ℂ), ∀ {W η : ℝ}, 0<W → 0<η → (8/3:ℝ)*η⁻¹^2<W →
      ∀ (s : ℂ) (z : F → ℂ) (r : J[l] → M) (Y : J[l] → ComplexUnitary F),
      let d := α*z 1-β*z 0
      let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
      let H : M := !![0,1;0,0]
      let P := ginibreRingPhysicalSchurCost x H
      let X := fun i ↦ r i-ginibreRingRadialShift z Y i
      let C := crossoverSchurPinSpecialMatrix z (Matrix.diagonal z-d • H)
        (ginibreGramBlockAmplitude B) (ginibreGramBlockComplement B) X Y
      let Δ := (ginibreTangentFourierDeterminant l (‖s‖^2):ℂ)^4
      let c := ((l+1:ℝ)/P)*ginibreRingPhysicalSchurTriangularWeight x s z W (fun _ ↦ -d)
      let G := crossoverSchurPinBlockProduct C η*Real.exp (2*η⁻¹^2*crossoverSchurPinDiagonalEnergy C)
      let g := (8/3:ℝ)*η⁻¹^2
      ‖ginibreCanonicalShiftedSchurIntegral s z W x r Y - c • (C.det/Δ)‖ ≤
        ‖c‖*((Real.sqrt G*(Real.exp (1/2)+1)*(g*W/(W-g)^2))/‖Δ‖) := by
  obtain ⟨P,α,β,hP,hEq,hId⟩ := exists_ginibreCanonicalShiftedSchurIntegral_rankTwo_wick_with_precision x
  refine ⟨α,β,?_⟩
  intro W η hW hη hg s z r Y d B H prec X C Δ c G g
  have hp : P=prec := hEq
  have hid := hId hW s z r Y
  dsimp only at hid
  rw [hp] at hid
  let D := crossoverSchurPinSpecialPolynomial z (Matrix.diagonal z-d • H) H
    (ginibreGramBlockAmplitude B) (ginibreGramBlockComplement B) X Y
  change ginibreCanonicalShiftedSchurIntegral s z W x r Y =
    c • (crossoverSchurPinWickSum (Real.toNNReal ((2*(W*prec))⁻¹)) D/Δ) at hid
  have he := (canonicalRankTwo_marked_pin_comparison hL x hW hη z (Matrix.diagonal z-d • H) X Y hg).2.2
  rw [hid,← smul_sub,← sub_div,norm_smul,norm_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (norm_nonneg _)) (norm_nonneg _)

end NHBandPoisson
