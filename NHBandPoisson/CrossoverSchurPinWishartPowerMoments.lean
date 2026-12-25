module

public import NHBandPoisson.CrossoverSchurPinRadialPolynomial
public import Mathlib.Probability.Independence.Integration

/-! All fixed powers of the rank-two radial polynomial have a centered
one-site moment at a cost exponential in inverse bandwidth. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set ProbabilityTheory
open scoped Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

theorem crossoverSchurPinRadialPolynomial_pow_on_chart (m : ℕ) (R : M)
    (h : ginibreWishartClippedDeviationSq R ≤ 1/4) :
    crossoverSchurPinRadialPolynomial R ^ m ≤
      (Real.exp ((8*(m:ℝ))*ginibreWishartCenteredTrace R) +
        Real.exp ((16*(m:ℝ))*ginibreWishartClippedDeviationSq R))/2 := by
  let t := 8*ginibreWishartCenteredTrace R
  let s := 16*ginibreWishartClippedDeviationSq R
  let a := Real.exp t
  let b := Real.exp s
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x^m) := convexOn_pow m
  have hhalf : (0:ℝ)≤1/2 := by norm_num
  have hsum : (1/2:ℝ)+1/2=1 := by norm_num
  have hc := hconv.2 (show a∈Set.Ici 0 from Real.exp_nonneg _)
    (show b∈Set.Ici 0 from Real.exp_nonneg _) hhalf hhalf hsum
  apply (pow_le_pow_left₀ (crossoverSchurPinRadialPolynomial_nonneg R)
    (crossoverSchurPinRadialPolynomial_on_chart R h) m).trans
  have he₁ : (8*(m:ℝ))*ginibreWishartCenteredTrace R=(m:ℝ)*t := by dsimp only [t]; ring
  have he₂ : (16*(m:ℝ))*ginibreWishartClippedDeviationSq R=(m:ℝ)*s := by dsimp only [s]; ring
  rw [he₁,he₂,Real.exp_nat_mul,Real.exp_nat_mul]
  dsimp only [smul_eq_mul] at hc
  convert hc using 2 <;> dsimp only [a,b,t,s] <;> ring

theorem exists_lintegral_crossoverSchurPinRadialPolynomial_pow_le (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {W : ℕ}, 4096*(m+1)≤W →
      (∫⁻ R : M, ENNReal.ofReal (crossoverSchurPinRadialPolynomial R ^ m) ∂ginibreScaledWishartLaw (W:ℝ) W 2)
        ≤ ENNReal.ofReal (Real.exp (C/W)) := by
  obtain ⟨A,hA,hMom⟩ := exists_lintegral_exp_ginibreWishartClippedDeviationSq_le (k:=2) (by decide)
  let B := max (4*(8*(m:ℝ))^2) ((16*(m:ℝ))*A)
  let K := Real.exp (128*(m:ℝ))+16*(2*256^2)
  have hB : 0≤B := (by positivity : 0≤4*(8*(m:ℝ))^2).trans (le_max_left _ _)
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨B+K,by positivity,?_⟩
  intro W hWide
  let w := (W:ℝ)
  let μ := ginibreScaledWishartLaw w W 2
  have hw : 0<w := by dsimp only [w]; exact_mod_cast (by omega : 0<W)
  have h4096 : 4096*((m:ℝ)+1)≤w := by dsimp only [w]; exact_mod_cast hWide
  have hm₀ : 0≤(m:ℝ) := Nat.cast_nonneg m
  have hNat : 2*(32*m)≤W := by omega
  let T (R : M) := ENNReal.ofReal (Real.exp ((8*(m:ℝ))*ginibreWishartCenteredTrace R))
  let S (R : M) := ENNReal.ofReal (Real.exp ((16*(m:ℝ))*ginibreWishartClippedDeviationSq R))
  let N (R : M) := ENNReal.ofReal ((1+‖R‖)^(32*m))
  let bad := {R : M | 1/4<ginibreWishartClippedDeviationSq R}
  let q (R : M) := ENNReal.ofReal (1/2)*(T R+S R)
  let p (R : M) := ENNReal.ofReal w⁻¹*N R
  have hT : Measurable T := (Real.measurable_exp.comp (measurable_ginibreWishartCenteredTrace.const_mul _)).ennreal_ofReal
  have hS : Measurable S := (Real.measurable_exp.comp (measurable_ginibreWishartClippedDeviationSq.const_mul _)).ennreal_ofReal
  have hN : Measurable N := by dsimp [N];fun_prop
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const measurable_ginibreWishartClippedDeviationSq
  have hq : Measurable q := measurable_const.mul (hT.add hS)
  have hp : Measurable p := measurable_const.mul hN
  have hpt (R : M) : ENNReal.ofReal (crossoverSchurPinRadialPolynomial R ^ m) ≤
      (q R+p R)+bad.indicator (fun _ ↦ ENNReal.ofReal w) R := by
    by_cases h : R∈bad
    · rw [Set.indicator_of_mem h]
      apply le_trans _ (add_le_add (le_add_of_nonneg_left (zero_le : 0≤q R)) le_rfl)
      dsimp only [p,N]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le),← ENNReal.ofReal_add (by positivity) hw.le]
      apply ENNReal.ofReal_le_ofReal
      have hx := pow_le_pow_left₀ (crossoverSchurPinRadialPolynomial_nonneg R)
        (crossoverSchurPinRadialPolynomial_le_power R) m
      rw [← pow_mul] at hx
      let Z := (1+‖R‖)^(16*m)
      have hZ : (1+‖R‖)^(32*m)=Z^2 := by dsimp only [Z]; rw [← pow_mul]; congr 1; omega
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
      exact (crossoverSchurPinRadialPolynomial_pow_on_chart m R (le_of_not_gt h)).trans_eq (by ring)
  have hI₁ : (∫⁻ R, T R ∂μ) ≤ ENNReal.ofReal (Real.exp (B/w)) := by
    apply (lintegral_exp_ginibreWishartCenteredTrace_le (k:=2) (W:=W) (by decide) (by omega) (a:=8*(m:ℝ)) (by rw [abs_of_nonneg (by positivity)]; linarith)).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hw.le
    norm_num only [Nat.cast_ofNat]
    exact le_max_left _ _
  have hI₂ : (∫⁻ R, S R ∂μ) ≤ ENNReal.ofReal (Real.exp (B/w)) := by
    apply (hMom (W:=W) (by omega) (a:=16*(m:ℝ)) (by positivity) (by change 16*(m:ℝ)≤w/128;linarith)).trans
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ((mul_comm A (16*(m:ℝ))).le.trans (le_max_right _ _)) hw.le))
  have hP : (∫⁻ R, N R ∂μ)≤ENNReal.ofReal (Real.exp (128*(m:ℝ))) := by
    have h := lintegral_ginibreScaledWishartLaw_one_add_norm_pow_le (k:=2) (r:=W)
      (by decide) (by omega) (32*m) hNat
    convert h using 3
    push_cast
    ring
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
  have he : (∫⁻ R, ENNReal.ofReal (crossoverSchurPinRadialPolynomial R ^ m) ∂μ) ≤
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
    linarith only [hOne,show w⁻¹*Real.exp (128*(m:ℝ)) = Real.exp (128*(m:ℝ))/w by ring]
  apply he.trans (ENNReal.ofReal_le_ofReal ?_)
  change Real.exp (B/w)+K/w ≤ Real.exp ((B+K)/w)
  rw [add_div B K w,Real.exp_add]
  have h₁ := Real.one_le_exp (div_nonneg hB hw.le)
  have h₂ := Real.add_one_le_exp (K/w)
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg (B/w)),mul_le_mul_of_nonneg_right h₁ (div_nonneg hK.le hw.le)]

theorem exists_lintegral_prod_crossoverSchurPinRadialPolynomial_pow_le (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {J : Type*} [Fintype J] {W : ℕ}, 4096*(m+1)≤W →
      (∫⁻ R : J → M, ENNReal.ofReal (∏ i, crossoverSchurPinRadialPolynomial (R i)^m)
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W 2)) ≤
          ENNReal.ofReal (Real.exp (C*((Fintype.card J:ℝ)/(W:ℝ)))) := by
  obtain ⟨C,hC,hMom⟩ := exists_lintegral_crossoverSchurPinRadialPolynomial_pow_le m
  refine ⟨C,hC,?_⟩
  intro J _ W hW
  let μ := ginibreScaledWishartLaw (W:ℝ) W 2
  let P := Measure.pi (fun _ : J ↦ μ)
  let f (R : M) := ENNReal.ofReal (crossoverSchurPinRadialPolynomial R^m)
  let h (i : J) (R : J → M) := f (R i)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreScaledWishartLaw_self 2 W
  have hf : Measurable f := (measurable_crossoverSchurPinRadialPolynomial.pow_const m).ennreal_ofReal
  have hm (i : J) : Measurable (h i) := hf.comp (measurable_pi_apply i)
  have hi : iIndepFun h P := iIndepFun_pi (fun _ ↦ hf.aemeasurable)
  have hp (R : J → M) : ENNReal.ofReal (∏ i, crossoverSchurPinRadialPolynomial (R i)^m) = ∏ i, h i R :=
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ pow_nonneg (crossoverSchurPinRadialPolynomial_nonneg _) _)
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

end NHBandPoisson
