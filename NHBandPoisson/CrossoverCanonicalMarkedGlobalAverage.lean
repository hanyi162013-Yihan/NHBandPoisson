module

public import NHBandPoisson.CrossoverSchurPinTranslatedRadial
public import NHBandPoisson.CrossoverCanonicalSchurIntegralFreezing

/-! Full Wishart averaging for the complex Wick factor at nonzero
marks. The radial shifts and the marked diagonal energy are explicit
in the hypotheses and the constants. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem exists_canonicalRankTwo_marked_wick_global_average (D T E₀ : ℝ) {η : ℝ} (hη : 0<η)
    (hSmall : η^2≤1/4) (hCap : η^2≤Real.exp (-1)) :
    ∃ K : ℝ, 0<K ∧ ∀ {l W : ℕ}, 3≤l+1 → 4096≤W → 2*((8/3:ℝ)*η⁻¹^2) ≤ (W:ℝ) → (l+1:ℝ)/(W:ℝ) ≤ D →
      ∀ (x : (J[l] → M) → U[l]) (Y : (J[l] → M) → J[l] → ComplexUnitary F)
        (z : (J[l] → M) → F → ℂ) (A : (J[l] → M) → M) (S : (J[l] → M) → J[l] → M),
      let B R := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout (x R)))
      let Q R := ginibreGramBlockAmplitude (B R)
      let U R := ginibreGramBlockComplement (B R)
      let H : M := !![0,1;0,0]
      let P R := ginibreRingPhysicalSchurCost (x R) H
      let X (R : J[l] → M) := fun i ↦ R i+S R i
      let C R := crossoverSchurPinSpecialMatrix (z R) (A R) (Q R) (U R) (X R) (Y R)
      let p R := crossoverSchurPinSpecialPolynomial (z R) (A R) H (Q R) (U R) (X R) (Y R)
      let μ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W 2)
      (∀ R, (∑ i, crossoverSchurPinHS (S R i))≤T) →
      (∀ R, crossoverSchurPinDiagonalEnergy (C R)≤E₀) →
      (∫⁻ R, ENNReal.ofReal ‖crossoverSchurPinWickSum (Real.toNNReal ((2*((W:ℝ)*P R))⁻¹)) (p R)-(C R).det‖ ∂μ) ≤
        ENNReal.ofReal (K/(W:ℝ)) := by
  obtain ⟨L,hL₀,hMom⟩ := exists_lintegral_prod_crossoverSchurPinRadialPolynomial_le
  let g := (8/3:ℝ)*η⁻¹^2
  let c := Real.exp (1/2)+1
  let Z := 256*Real.exp (16*T)*Real.exp (2*η⁻¹^2*E₀)
  have hg : 0<g := by dsimp [g]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have hZ : 0<Z := by dsimp [Z]; positivity
  refine ⟨c*(4*g)*(1+Z*Real.exp (L*D)),by positivity,?_⟩
  intro l W hL hWide hBand hRatio x Y z A S B Q U H P X C p μ hS hE
  have hW : (0:ℝ)<W := by exact_mod_cast (by omega : 0<W)
  change 2*g≤(W:ℝ) at hBand
  have hgt : g<(W:ℝ) := by linarith
  have hrate : g*(W:ℝ)/((W:ℝ)-g)^2 ≤ (4*g)/(W:ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hgt)) hW]
    have hp := pow_le_pow_left₀ hW.le (show (W:ℝ)≤2*((W:ℝ)-g) by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_left hp hg.le]
  let f (R : J[l] → M) := ∏ i, crossoverSchurPinRadialPolynomial (R i)
  have hf (R : J[l] → M) : 0≤f R := Finset.prod_nonneg (fun i _ ↦ crossoverSchurPinRadialPolynomial_nonneg _)
  have hM : (∫⁻ R, ENNReal.ofReal (f R) ∂μ) ≤ ENNReal.ofReal (Real.exp (L*D)) :=
    (hMom (J:=J[l]) hWide).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by simpa using hRatio) hL₀.le)))
  let δ (R : J[l] → M) := ‖crossoverSchurPinWickSum (Real.toNNReal ((2*((W:ℝ)*P R))⁻¹)) (p R)-(C R).det‖
  have hb (R : J[l] → M) : ENNReal.ofReal (δ R) ≤ ENNReal.ofReal (c*(4*g)/(W:ℝ))*(1+ENNReal.ofReal Z*ENNReal.ofReal (f R)) := by
    have hqb := ginibreCanonicalConeFrame_aligned (x R)
    have hCov := (canonicalRankTwoPin_mean_cost hL (x R)).1
    have hF := crossoverSchurPinBlockProduct_le_global_radial hL (z R) (A R) (Q R) (U R) (X R) (Y R) hqb.1 hqb.2.1 hCov hSmall hCap
    have hTr := prod_crossoverSchurPinRadialPolynomial_add_le R (S R) (hS R)
    let G := crossoverSchurPinBlockProduct (C R) η * Real.exp (2*η⁻¹^2*crossoverSchurPinDiagonalEnergy (C R))
    have hGG : G≤Z*f R := by
      have hRad := hF.trans (mul_le_mul_of_nonneg_left hTr (by norm_num : (0:ℝ)≤256))
      have hh := mul_le_mul hRad (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE R) (by positivity : 0≤2*η⁻¹^2)))
        (Real.exp_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤256) (mul_nonneg (hf R) (Real.exp_nonneg _)))
      apply hh.trans_eq
      dsimp only [Z,f]
      ring
    have hG₀ : 0≤G := mul_nonneg (crossoverSchurPinBlockProduct_pos _ hη).le (Real.exp_nonneg _)
    have hr : Real.sqrt G ≤ 1+Z*f R := by
      have hu : Real.sqrt G ≤ 1+G := by nlinarith only [sq_nonneg (Real.sqrt G-1),Real.sq_sqrt hG₀,hG₀]
      linarith
    have he := (canonicalRankTwo_marked_pin_comparison hL (x R) hW hη (z R) (A R) (X R) (Y R) hgt).2.2
    change δ R ≤ Real.sqrt G*c*(g*W/((W:ℝ)-g)^2) at he
    rw [← ENNReal.ofReal_mul hZ.le,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (mul_nonneg hZ.le (hf R)),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply he.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hr hc.le) hrate (by positivity) (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hZ.le (hf R))) hc.le)).trans_eq _)
    ring
  let _ : IsProbabilityMeasure μ := by
    let _ := isProbabilityMeasure_ginibreScaledWishartLaw_self 2 W
    dsimp only [μ]
    infer_instance
  apply (lintegral_mono hb).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hM))).trans_eq
  rw [← ENNReal.ofReal_mul hZ.le,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end NHBandPoisson
