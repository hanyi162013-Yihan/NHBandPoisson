module

public import NHBandPoisson.CrossoverCanonicalPinFloorError
public import NHBandPoisson.CrossoverSchurPinWishartEnvelope

/-! Averaging the central determinant freezing error over the radial
Wishart field on its regular chart. The bound is uniform in the frame
and in all radial-dependent angular unitaries. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator ENNReal

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem exists_canonicalRankTwo_centered_pin_radial_average (D : ℝ) {η : ℝ} (hη : 0<η) (hCap : η^2≤Real.exp (-1)) :
    ∃ K : ℝ, 0<K ∧ ∀ {l W : ℕ}, 3≤l+1 → 4096≤W → 2*((4/3:ℝ)*η⁻¹^2) ≤ (W:ℝ) → (l+1:ℝ)/(W:ℝ) ≤ D →
      ∀ (x : U[l]) (Y : (J[l] → M) → J[l] → ComplexUnitary F),
      let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
      let Q := ginibreGramBlockAmplitude B
      let U := ginibreGramBlockComplement B
      let H : M := !![0,1;0,0]
      let P := ginibreRingPhysicalSchurCost x H
      let C (R : J[l] → M) := crossoverSchurPinSpecialMatrix 0 0 Q U R (Y R)
      let μ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W 2)
      (∫⁻ R in crossoverSchurPinWishartTube, ∫⁻ u : ℂ, ENNReal.ofReal
        |‖ginibreRingSpecialRadialFactor 0 (u • H) Q U R (Y R)‖^2-‖(C R).det‖^2|
        ∂crossoverSchurPinGaussian ((W:ℝ)*P) ∂μ) ≤ ENNReal.ofReal (K/(W:ℝ)) := by
  obtain ⟨A,hA,hMom⟩ := exists_crossoverSchurPinWishartEnvelope (k:=2) (by decide) D
  let g := (4/3:ℝ)*η⁻¹^2
  let c := 2*(Real.exp (1/2)+1)
  have hg : 0<g := by dsimp [g]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c*(4*g)*A,by positivity,?_⟩
  intro l W hL hWide hSmall hRatio x Y B Q U H P C μ
  have hW : (0:ℝ)<W := by exact_mod_cast (by omega : 0<W)
  have hW' : (4096:ℝ)≤W := by exact_mod_cast hWide
  change 2*g≤(W:ℝ) at hSmall
  have hgt : g<(W:ℝ) := by linarith
  have hrate : g*(W:ℝ)/((W:ℝ)-g)^2 ≤ (4*g)/(W:ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hgt)) hW]
    have hpow := pow_le_pow_left₀ hW.le (show (W:ℝ)≤2*((W:ℝ)-g) by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_left hpow hg.le]
  let t (R : J[l] → M) := (2:ℝ)^2+2*2*ginibreWishartFieldCenteredTrace R+2^2*ginibreWishartFieldClippedOperatorEnergy R
  have hM : (∫⁻ R, ENNReal.ofReal (Real.exp (t R)) ∂μ)≤ENNReal.ofReal A := by
    apply hMom (J:=J[l]) (by omega)
    · norm_num; linarith
    · norm_num; linarith
    · simpa using hRatio
  have hqb := ginibreCanonicalConeFrame_aligned x
  have hCov := (canonicalRankTwoPin_mean_cost hL x).1
  let e (R : J[l] → M) := ∫⁻ u : ℂ, ENNReal.ofReal |‖ginibreRingSpecialRadialFactor 0 (u • H) Q U R (Y R)‖^2-‖(C R).det‖^2|
    ∂crossoverSchurPinGaussian ((W:ℝ)*P)
  have he (R : J[l] → M) (hR : R∈crossoverSchurPinWishartTube) :
      e R ≤ ENNReal.ofReal (c*(4*g)/(W:ℝ))*ENNReal.ofReal (Real.exp (t R)) := by
    apply (canonicalRankTwo_centered_pin_floor_bounds hL x hW hη R (Y R) hgt).2.trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hF := crossoverSchurPinBlockProduct_le_clipped_radial hL 0 0 Q U R (Y R) hqb.1 hqb.2.1 hCov hCap hR
    change crossoverSchurPinBlockProduct (C R) η ≤ Real.exp (t R) at hF
    change crossoverSchurPinBlockProduct (C R) η*c*(g*W/((W:ℝ)-g)^2) ≤ _
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hF hc.le) hrate (by positivity) (by positivity)).trans_eq
    ring
  change (∫⁻ R in crossoverSchurPinWishartTube, e R ∂μ) ≤ _
  apply (lintegral_mono_ae ((ae_restrict_mem measurableSet_crossoverSchurPinWishartTube).mono he)).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul' le_rfl ((lintegral_mono' Measure.restrict_le_self (fun _ ↦ le_rfl)).trans hM)).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end NHBandPoisson
