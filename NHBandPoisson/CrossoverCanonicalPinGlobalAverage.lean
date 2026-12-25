module

public import NHBandPoisson.CrossoverCanonicalPinRadialAverage
public import NHBandPoisson.CrossoverSchurPinWishartPolynomial

/-! The central special determinant can be frozen over the entire
Gaussian pin plane and the entire product Wishart radial law. The
frame and angular unitaries may depend on the radial field. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem exists_lintegral_prod_crossoverSchurPinRadialPolynomial_le :
    ∃ C : ℝ, 0<C ∧ ∀ {J : Type*} [Fintype J] {W : ℕ}, 4096≤W →
      (∫⁻ R : J → M, ENNReal.ofReal (∏ i, crossoverSchurPinRadialPolynomial (R i))
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W 2)) ≤
          ENNReal.ofReal (Real.exp (C*((Fintype.card J:ℝ)/(W:ℝ)))) := by
  obtain ⟨C,hC,hMom⟩ := exists_lintegral_crossoverSchurPinRadialPolynomial_le
  refine ⟨C,hC,?_⟩
  intro J _ W hW
  let μ := ginibreScaledWishartLaw (W:ℝ) W 2
  let P := Measure.pi (fun _ : J ↦ μ)
  let f (R : M) := ENNReal.ofReal (crossoverSchurPinRadialPolynomial R)
  let h (i : J) (R : J → M) := f (R i)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreScaledWishartLaw_self 2 W
  have hf : Measurable f := measurable_crossoverSchurPinRadialPolynomial.ennreal_ofReal
  have hm (i : J) : Measurable (h i) := hf.comp (measurable_pi_apply i)
  have hi : iIndepFun h P := iIndepFun_pi (fun _ ↦ hf.aemeasurable)
  have hp (R : J → M) : ENNReal.ofReal (∏ i, crossoverSchurPinRadialPolynomial (R i)) = ∏ i, h i R :=
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ crossoverSchurPinRadialPolynomial_nonneg _)
  change (∫⁻ R : J → M, _ ∂P) ≤ _
  simp only [hp]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ h hi hm]
  calc
    _ ≤ ∏ _ : J, ENNReal.ofReal (Real.exp (C/(W:ℝ))) := by
      apply Finset.prod_le_prod
      intro i _
      exact ((measurePreserving_eval (μ:=fun _ : J ↦ μ) i).lintegral_comp hf).le.trans (hMom hW)
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      congr 2
      ring

theorem exists_canonicalRankTwo_centered_pin_global_average (D : ℝ) {η : ℝ} (hη : 0<η)
    (hSmall : η^2≤1/4) (hCap : η^2≤Real.exp (-1)) :
    ∃ K : ℝ, 0<K ∧ ∀ {l W : ℕ}, 3≤l+1 → 4096≤W → 2*((4/3:ℝ)*η⁻¹^2) ≤ (W:ℝ) → (l+1:ℝ)/(W:ℝ) ≤ D →
      ∀ (x : (J[l] → M) → U[l]) (Y : (J[l] → M) → J[l] → ComplexUnitary F),
      let B R := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout (x R)))
      let Q R := ginibreGramBlockAmplitude (B R)
      let U R := ginibreGramBlockComplement (B R)
      let H : M := !![0,1;0,0]
      let P R := ginibreRingPhysicalSchurCost (x R) H
      let C (R : J[l] → M) := crossoverSchurPinSpecialMatrix 0 0 (Q R) (U R) R (Y R)
      let μ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W 2)
      (∫⁻ R, ∫⁻ u : ℂ, ENNReal.ofReal
        |‖ginibreRingSpecialRadialFactor 0 (u • H) (Q R) (U R) R (Y R)‖^2-‖(C R).det‖^2|
        ∂crossoverSchurPinGaussian ((W:ℝ)*P R) ∂μ) ≤ ENNReal.ofReal (K/(W:ℝ)) := by
  obtain ⟨A,hA,hMom⟩ := exists_lintegral_prod_crossoverSchurPinRadialPolynomial_le
  let g := (4/3:ℝ)*η⁻¹^2
  let c := 2*(Real.exp (1/2)+1)
  have hg : 0<g := by dsimp [g]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨256*c*(4*g)*Real.exp (A*D),by positivity,?_⟩
  intro l W hL hWide hBand hRatio x Y B Q U H P C μ
  have hW : (0:ℝ)<W := by exact_mod_cast (by omega : 0<W)
  change 2*g≤(W:ℝ) at hBand
  have hgt : g<(W:ℝ) := by linarith
  have hrate : g*(W:ℝ)/((W:ℝ)-g)^2 ≤ (4*g)/(W:ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hgt)) hW]
    have hpow := pow_le_pow_left₀ hW.le (show (W:ℝ)≤2*((W:ℝ)-g) by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_left hpow hg.le]
  let Z (R : J[l] → M) := ∏ i, crossoverSchurPinRadialPolynomial (R i)
  let e (R : J[l] → M) := ∫⁻ u : ℂ, ENNReal.ofReal |‖ginibreRingSpecialRadialFactor 0 (u • H) (Q R) (U R) R (Y R)‖^2-‖(C R).det‖^2|
    ∂crossoverSchurPinGaussian ((W:ℝ)*P R)
  have he (R : J[l] → M) : e R ≤ ENNReal.ofReal (256*c*(4*g)/(W:ℝ))*ENNReal.ofReal (Z R) := by
    have hqb := ginibreCanonicalConeFrame_aligned (x R)
    have hCov := (canonicalRankTwoPin_mean_cost hL (x R)).1
    have hF := crossoverSchurPinBlockProduct_le_global_radial hL 0 0 (Q R) (U R) R (Y R) hqb.1 hqb.2.1 hCov hSmall hCap
    have hZ : 0≤Z R := Finset.prod_nonneg (fun i _ ↦ crossoverSchurPinRadialPolynomial_nonneg _)
    apply (canonicalRankTwo_centered_pin_floor_bounds hL (x R) hW hη R (Y R) hgt).2.trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change crossoverSchurPinBlockProduct (C R) η*c*(g*W/((W:ℝ)-g)^2) ≤ _
    change crossoverSchurPinBlockProduct (C R) η ≤ 256*Z R at hF
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hF hc.le) hrate (by positivity) (by positivity)).trans_eq
    ring
  have hM : (∫⁻ R, ENNReal.ofReal (Z R) ∂μ) ≤ ENNReal.ofReal (Real.exp (A*D)) := by
    exact (hMom (J:=J[l]) hWide).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by simpa using hRatio) hA.le)))
  apply (lintegral_mono he).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul' le_rfl hM).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end NHBandPoisson
