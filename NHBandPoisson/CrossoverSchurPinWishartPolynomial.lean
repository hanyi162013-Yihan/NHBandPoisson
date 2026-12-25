module

public import NHBandPoisson.CrossoverSchurPinRadialPolynomialBound

/-! The exact rank-two Wishart law integrates the global radial
polynomial at a cost exponential in inverse bandwidth per site. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

theorem exists_lintegral_crossoverSchurPinRadialPolynomial_le :
    ∃ C : ℝ, 0<C ∧ ∀ {W : ℕ}, 4096≤W →
      (∫⁻ R : M, ENNReal.ofReal (crossoverSchurPinRadialPolynomial R) ∂ginibreScaledWishartLaw (W:ℝ) W 2)
        ≤ ENNReal.ofReal (Real.exp (C/W)) := by
  obtain ⟨A,hA,hMom⟩ := exists_lintegral_exp_ginibreWishartClippedDeviationSq_le (k:=2) (by decide)
  let B := max 256 (16*A)
  let K := Real.exp 128+16*(2*256^2)
  have hB : 0≤B := (by norm_num : (0:ℝ)≤256).trans (le_max_left _ _)
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨B+K,by positivity,?_⟩
  intro W hWide
  let w := (W:ℝ)
  let μ := ginibreScaledWishartLaw w W 2
  have hw : 0<w := by dsimp only [w]; exact_mod_cast (by omega : 0<W)
  have h4096 : (4096:ℝ)≤w := by dsimp only [w]; exact_mod_cast hWide
  let T (R : M) := ENNReal.ofReal (Real.exp (8*ginibreWishartCenteredTrace R))
  let S (R : M) := ENNReal.ofReal (Real.exp (16*ginibreWishartClippedDeviationSq R))
  let N (R : M) := ENNReal.ofReal ((1+‖R‖)^32)
  let bad := {R : M | 1/4<ginibreWishartClippedDeviationSq R}
  let q (R : M) := ENNReal.ofReal (1/2)*(T R+S R)
  let p (R : M) := ENNReal.ofReal w⁻¹*N R
  have hT : Measurable T := (Real.measurable_exp.comp (measurable_ginibreWishartCenteredTrace.const_mul _)).ennreal_ofReal
  have hS : Measurable S := (Real.measurable_exp.comp (measurable_ginibreWishartClippedDeviationSq.const_mul _)).ennreal_ofReal
  have hN : Measurable N := by dsimp [N];fun_prop
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const measurable_ginibreWishartClippedDeviationSq
  have hq : Measurable q := measurable_const.mul (hT.add hS)
  have hp : Measurable p := measurable_const.mul hN
  have hpt (R : M) : ENNReal.ofReal (crossoverSchurPinRadialPolynomial R) ≤
      (q R+p R)+bad.indicator (fun _ ↦ ENNReal.ofReal w) R := by
    by_cases h : R∈bad
    · rw [Set.indicator_of_mem h]
      apply le_trans _ (add_le_add (le_add_of_nonneg_left (zero_le : 0≤q R)) le_rfl)
      dsimp only [p,N]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le),← ENNReal.ofReal_add (by positivity) hw.le]
      apply ENNReal.ofReal_le_ofReal
      have hx := crossoverSchurPinRadialPolynomial_le_power R
      let Z := (1+‖R‖)^16
      have hZ : (1+‖R‖)^32=Z^2 := by dsimp [Z];ring
      rw [hZ]
      apply hx.trans
      change Z≤w⁻¹*Z^2+w
      have hh := mul_nonneg (sq_nonneg (Z-w)) (inv_nonneg.mpr hw.le)
      have hw' := mul_inv_cancel₀ hw.ne'
      nlinarith only [hh,congrArg (fun a : ℝ ↦ a*Z) hw',congrArg (fun a : ℝ ↦ a*w) hw',show 0≤Z by dsimp [Z];positivity]
    · apply le_trans _ ((le_add_of_nonneg_right (zero_le : 0≤p R)).trans (le_add_of_nonneg_right (by positivity)))
      dsimp only [q,T,S]
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)]
      apply ENNReal.ofReal_le_ofReal
      exact (crossoverSchurPinRadialPolynomial_on_chart R (le_of_not_gt h)).trans_eq (by ring)
  have hI₁ : (∫⁻ R, T R ∂μ) ≤ ENNReal.ofReal (Real.exp (B/w)) := by
    apply (lintegral_exp_ginibreWishartCenteredTrace_le (k:=2) (W:=W) (by decide) (by omega) (a:=8) (by norm_num;linarith)).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hw.le
    exact (by norm_num : 2*(2:ℝ)*8^2=256).le.trans (le_max_left _ _)
  have hI₂ : (∫⁻ R, S R ∂μ) ≤ ENNReal.ofReal (Real.exp (B/w)) := by
    apply (hMom (W:=W) (by omega) (a:=16) (by norm_num) (by change 16≤w/128;linarith)).trans
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ((mul_comm A 16).le.trans (le_max_right _ _)) hw.le))
  have hP : (∫⁻ R, N R ∂μ)≤ENNReal.ofReal (Real.exp 128) := by
    simpa only [Nat.cast_ofNat,show 2*(2:ℝ)*32=128 by norm_num] using
      lintegral_ginibreScaledWishartLaw_one_add_norm_pow_le (k:=2) (r:=W) (by decide) (by omega) 32 (by omega)
  have hTail : μ bad ≤ ENNReal.ofReal (16*Real.exp (-(w/256))) := by
    have hh := measure_ginibreWishartClippedDeviationSq_gt_le (k:=2) (W:=W) (by omega) (t:=1/4) (by norm_num)
    refine hh.trans_eq (congrArg ENNReal.ofReal ?_)
    dsimp only [w];norm_num;ring
  have hOne : w*(16*Real.exp (-(w/256))) ≤ (16*(2*256^2))/w := by
    rw [Real.exp_neg,le_div_iff₀ hw]
    have h := Real.pow_div_factorial_le_exp (w/256) (by positivity) 2
    norm_num at h
    have h' : w^2 ≤ (2*256^2)*Real.exp (w/256) := by nlinarith only [h]
    field_simp [Real.exp_ne_zero]
    nlinarith only [h']
  have he : (∫⁻ R, ENNReal.ofReal (crossoverSchurPinRadialPolynomial R) ∂μ) ≤
      ENNReal.ofReal (Real.exp (B/w)+K/w) := by
    apply (lintegral_mono hpt).trans
    have hqp : Measurable (fun R ↦ q R+p R) := hq.add hp
    rw [lintegral_add_left hqp,lintegral_add_left hq,lintegral_indicator_const hbad]
    dsimp only [q,p]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hT,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (add_le_add (add_le_add (mul_le_mul' le_rfl (add_le_add hI₁ hI₂)) (mul_le_mul' le_rfl hP)) (mul_le_mul' le_rfl hTail)).trans
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le),← ENNReal.ofReal_mul hw.le,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [K]
    rw [add_div]
    linarith only [hOne,show w⁻¹*Real.exp 128 = Real.exp 128/w by ring]
  apply he.trans (ENNReal.ofReal_le_ofReal ?_)
  change Real.exp (B/w)+K/w ≤ Real.exp ((B+K)/w)
  rw [add_div B K w,Real.exp_add]
  have h₁ := Real.one_le_exp (div_nonneg hB hw.le)
  have h₂ := Real.add_one_le_exp (K/w)
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg (B/w)),mul_le_mul_of_nonneg_right h₁ (div_nonneg hK.le hw.le)]

end NHBandPoisson
