module

public import NHBandPoisson.CrossoverRankOneRadialGamma
public import NHBandPoisson.CrossoverRankOneAngularPenalty

/-! The single-site absolute radial estimate (16.4). The small
radials are controlled by a fixed gamma lower-tail deviation. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 5500000 in
theorem exists_crossoverRankOneRadialAngularDefect_le {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (j : ℕ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, 1≤n → 2*j≤n+1 →
      ∀ {q p x : ℝ}, 0≤q → q≤1-δ → |p|≤Real.pi → |x|≤Real.pi →
      let W := (n+1:ℝ)
      let T := crossoverRankOneAngularFactor p x
      (∫⁻ R in Ici (0:ℝ), ENNReal.ofReal
        (W*Real.exp (-W*R)*(1+R)^j*‖(q:ℂ)+T*(R:ℂ)‖^n))≤
      ENNReal.ofReal (C*crossoverRadialGammaConstant n W q*Real.exp (-c*W*(p^2+x^2))) := by
  let b := -(δ/2)-Real.log (1-δ/2)
  have hHalf : δ/2<1 := by linarith only [hδ']
  have hb : 0<b := ginibreGamma_lowerDeviation_rate_pos (half_pos hδ) hHalf
  let c := min (δ/(36*Real.pi^2)) (b/(2*Real.pi^2))
  have hc : 0<c := lt_min (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])
  let C := Real.exp (2*j)+(2:ℝ)^j
  refine ⟨c,C,hc,by unfold C; positivity,?_⟩
  intro n hn hWj q p x hq hq' hp hx W T
  have hW : 0<W := by unfold W; positivity
  let s := p^2+x^2
  let z := Real.exp (-c*W*s)
  let K := crossoverRadialGammaConstant n W q
  let μ := gammaMeasure W W
  have hK : 0≤K := by unfold K crossoverRadialGammaConstant; positivity
  have hs : 0≤s := by unfold s; positivity
  have hsB : s≤2*Real.pi^2 := by
    unfold s
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hp 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at h₁ h₂
    linarith only [h₁,h₂]
  have hExpo : Real.exp (-(n:ℝ)*(δ/(18*Real.pi^2))*s)≤z := by
    apply Real.exp_le_exp.mpr
    have h₁ : c≤δ/(36*Real.pi^2) := min_le_left _ _
    have h₂ : W≤2*(n:ℝ) := by unfold W; have h := (show (1:ℝ)≤n by exact_mod_cast hn); linarith
    have he : (δ/(36*Real.pi^2))* (2*(n:ℝ))=(n:ℝ)*(δ/(18*Real.pi^2)) := by ring
    have hCW := (mul_le_mul h₁ h₂ hW.le (by positivity : 0≤δ/(36*Real.pi^2))).trans_eq he
    linarith only [mul_le_mul_of_nonneg_right hCW hs]
  have hE₂ : Real.exp (-W*b)≤z := by
    apply Real.exp_le_exp.mpr
    have h₁ : c≤b/(2*Real.pi^2) := min_le_right _ _
    have he : b/(2*Real.pi^2)*(2*Real.pi^2)=b := by field_simp [Real.pi_ne_zero]
    have h := (mul_le_mul h₁ hsB hs (by positivity : 0≤b/(2*Real.pi^2))).trans_eq he
    have := mul_le_mul_of_nonneg_left h hW.le
    nlinarith only [this]
  let F (R : ℝ) := ENNReal.ofReal z*ENNReal.ofReal ((1+R)^j)+
    (Iic (δ/2)).indicator (fun _ ↦ ENNReal.ofReal ((2:ℝ)^j)) R
  have hF : Measurable F :=
    (measurable_const.mul (((measurable_id.const_add 1).pow_const j).ennreal_ofReal)).add
      (measurable_const.indicator measurableSet_Iic)
  have hPoint (R : ℝ) (hR : 0≤R) :
      ENNReal.ofReal (W*Real.exp (-W*R)*(1+R)^j*‖(q:ℂ)+T*(R:ℂ)‖^n)≤
        ENNReal.ofReal (W*Real.exp (-W*R)*(q+R)^n)*F R := by
    have hExpR : 0≤W*Real.exp (-W*R) := by positivity
    have hPoly : 0≤(1+R)^j := by positivity
    have hT : ‖T‖≤1 :=
      (norm_crossoverRankOneAngularFactor_le_one_sub p x hp hx).trans (sub_le_self _ (by positivity))
    have hnq : ‖(q:ℂ)+T*(R:ℂ)‖≤q+R := by
      calc
        _ ≤ q+‖T‖*R := by simpa only [Complex.norm_real,Real.norm_of_nonneg hq,
          norm_mul,Real.norm_of_nonneg hR] using norm_add_le (q:ℂ) (T*(R:ℂ))
        _ ≤ _ := add_le_add_right ((mul_le_mul_of_nonneg_right hT hR).trans_eq (one_mul R)) q
    by_cases hr : δ/2≤R
    · have h0 := norm_crossoverRankOneAngularRadial_pow_le_regular n hδ hq hq' hr hp hx
      have h1 : ‖(q:ℂ)+T*(R:ℂ)‖^n≤(q+R)^n*z :=
        h0.trans (mul_le_mul_of_nonneg_left hExpo (by positivity))
      apply le_trans _ (mul_le_mul' le_rfl (le_self_add (a:=ENNReal.ofReal z*ENNReal.ofReal ((1+R)^j))))
      · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        exact ((mul_le_mul_of_nonneg_left h1 (mul_nonneg hExpR hPoly))).trans_eq (by ring)
    · have h1 : (1+R)^j≤(2:ℝ)^j := pow_le_pow_left₀ (by positivity)
        (by linarith only [le_of_not_ge hr,hδ']) _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hnq n
      have hF₂ : ENNReal.ofReal ((2:ℝ)^j)≤F R := by
        unfold F
        rw [indicator_of_mem (show R∈Iic (δ/2) from (le_of_not_ge hr))]
        exact le_add_self
      refine le_trans ?_ (mul_le_mul' le_rfl hF₂)
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact ((mul_le_mul (mul_le_mul_of_nonneg_left h1 hExpR) h2 (by positivity) (by positivity))).trans_eq
        (by ring)
  have hInner : (∫⁻ y in Ici q, F (y-q) ∂μ)≤ENNReal.ofReal z*ENNReal.ofReal (Real.exp (2*j))+
      ENNReal.ofReal ((2:ℝ)^j)*ENNReal.ofReal z := by
    unfold F
    have hShift : Measurable (fun y : ℝ ↦ ENNReal.ofReal z*ENNReal.ofReal ((1+(y-q))^j)) :=
      measurable_const.mul ((((measurable_id.sub_const q).const_add 1).pow_const j).ennreal_ofReal)
    rw [lintegral_add_left hShift,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hHigh := lintegral_crossoverUnitMeanGamma_polynomial_le hW hq j (by unfold W; exact_mod_cast hWj)
    have hLow : (∫⁻ y in Ici q, (Iic (δ/2)).indicator (fun _ ↦ ENNReal.ofReal ((2:ℝ)^j)) (y-q) ∂μ)≤
        ENNReal.ofReal ((2:ℝ)^j)*ENNReal.ofReal z := by
      have hL : (∫⁻ y in Ici q, (Iic (δ/2)).indicator (fun _ ↦ ENNReal.ofReal ((2:ℝ)^j)) (y-q) ∂μ)≤
          ENNReal.ofReal ((2:ℝ)^j)*μ (Iic (1-δ/2)) := by
        rw [← lintegral_indicator_const measurableSet_Iic]
        refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
        apply lintegral_mono
        intro y
        dsimp only
        by_cases hy : y-q∈Iic (δ/2)
        · have hy' : y∈Iic (1-δ/2) := by
            have h := (show y-q≤δ/2 from hy)
            change y≤1-δ/2
            linarith only [h,hq']
          rw [indicator_of_mem hy,indicator_of_mem hy']
        · rw [indicator_of_notMem hy]
          exact zero_le
      exact hL.trans (mul_le_mul' le_rfl
        ((crossoverUnitMeanGamma_lowerTail hW (half_pos hδ) hHalf).trans (ENNReal.ofReal_le_ofReal hE₂)))
    exact add_le_add (mul_le_mul' le_rfl (by simpa only [add_sub_assoc] using hHigh)) hLow
  have hAE := (ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ici (a:=(0:ℝ)))).mono hPoint
  refine (lintegral_mono_ae hAE).trans ?_
  rw [lintegral_crossoverRadialGamma n hW hq F hF]
  refine (mul_le_mul' le_rfl hInner).trans_eq ?_
  unfold C
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hK]
  congr 1
  ring

end NHBandPoisson
