module

public import NHBandPoisson.GinibrePhysicalGradeZeroEnvelopeMoments
public import NHBandPoisson.GinibrePhysicalGradeZeroNearFlat

/-! The true normalized triangular Gaussian integral tends to the
flat source factor in mean under the retained positive-frame law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

private theorem lintegral_le_main_add_squareMoment_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f main g : Ω → ℝ≥0∞) (hm : Measurable main) (hg : Measurable g)
    {S : Set Ω} (hS : MeasurableSet S)
    (hPt : ∀ᵐ x ∂μ, f x≤main x+S.indicator g x) :
    (∫⁻ x, f x ∂μ)≤(∫⁻ x, main x ∂μ)+(∫⁻ x, g x^2 ∂μ)^(1/2:ℝ)*(μ S)^(1/2:ℝ) := by
  let j : Ω → ℝ≥0∞ := S.indicator 1
  have hj : Measurable j := measurable_const.indicator hS
  have hJ : (∫⁻ x, j x^2 ∂μ)=μ S := by
    calc
      _ = ∫⁻ x, j x ∂μ := by
        apply lintegral_congr
        intro x
        by_cases hx : x∈S <;> simp [j,hx]
      _ = _ := lintegral_indicator_one hS
  have hEq (x : Ω) : S.indicator g x=g x*j x := by
    by_cases hx : x∈S <;> simp [j,hx]
  refine (lintegral_mono_ae hPt).trans ?_
  simp_rw [hEq]
  rw [lintegral_add_left hm]
  apply add_le_add le_rfl
  have hc : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hg.aemeasurable hj.aemeasurable
  simp only [Pi.mul_apply,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast,hJ] at h
  exact h

set_option maxHeartbeats 8500000 in
theorem exists_ginibreRingPhysicalGradeZero_integrated_rate
    {δ R : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (l+1:ℝ)/W≤η →
        ∀ (a : ℂ) (z : Fin (k+1) → ℂ), ‖a‖≤1 →
        let z₀ := ((l+1:ℝ)*W)*∑ j, ‖z j-a‖^2
        z₀≤R →
        (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=l) ε,
          ENNReal.ofReal |(ginibreRingPhysicalGradeZeroIntegral a x z W).toReal-Real.exp (-z₀)|
            ∂ginibreFrameNormalizedTrueTangentMeasure k l W q)≤
          C*(ENNReal.ofReal ((l+1:ℝ)/W))^(1/2:ℝ) := by
  obtain ⟨A,hA,Henv⟩ := exists_ginibreRingPhysicalGradeZeroIntegral_envelope k
  obtain ⟨B,K,hB,hK,Hnear⟩ := exists_ginibreRingPhysicalGradeZero_near_flat_rate k R
  let d : ℝ := 1/2
  have hd : 0<d := by norm_num [d]
  obtain ⟨W₄,ε₄,η₄,C₄,hε₄,hη₄,hC₄,H₄⟩ :=
    exists_ginibreFrameRetained_prefixDeviation_moment hδ hδ' k 2
  obtain ⟨W₅,η₅,ε₅,C₅,hη₅,hε₅,hC₅,H₅⟩ :=
    exists_lintegral_ginibreFrameNormalizedClosedQuartic_scaled_pow_le hδ hδ' k 0
  let t := min (1/(128*(k+1:ℝ))) (Real.sqrt (d/5)/(24*(k+1:ℝ)))
  let u := (d/B)^2
  have ht : 0<t := lt_min (by positivity) (by positivity)
  have hu : 0<u := by positivity
  obtain ⟨W₁,ε₁,η₁,C₁,hε₁,hη₁,hC₁,HTail⟩ :=
    exists_ginibrePhysicalGradeZeroTube_compl_mass_le hδ hδ' k ht hu
  let b := Fintype.card (FlagLowerEntry (k+1))
  obtain ⟨W₂,ε₂,η₂,C₂,hε₂,hη₂,hC₂,HM⟩ :=
    exists_lintegral_ginibrePhysicalSchurHeight_exp_moment hδ hδ' k (2*b)
      (show 0≤2*A by positivity)
  obtain ⟨W₃,η₃,hη₃,HP⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  let r := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  have hr : 0≤r := Real.sqrt_nonneg _
  let ε₃ := 1/(160*(1+r))
  have hε₃ : 0<ε₃ := by unfold ε₃; positivity
  let D : ℝ≥0∞ := 4*(C₂+1)
  let tail := D^(1/2:ℝ)*C₁^(1/2:ℝ)
  let Aη := 5*(24*(k+1:ℝ))^2
  let main := ENNReal.ofReal K*(ENNReal.ofReal B*(ENNReal.ofReal C₅)^(1/2:ℝ)+ENNReal.ofReal Aη*C₄)
  let C := main+tail
  have hD : D≠⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hC₂,ENNReal.one_ne_top⟩)
  have hTail : tail≠⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₁)
  have hMain : main≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₄⟩)
  have hC : C≠⊤ := ENNReal.add_ne_top.mpr ⟨hMain,hTail⟩
  refine ⟨max (max W₁ (max W₂ W₃)) (max W₄ W₅),
    min (min ε₁ (min ε₂ ε₃)) (min ε₄ ε₅),
    min (min η₁ (min η₂ η₃)) (min (min η₄ η₅) 1),C,
    lt_min (lt_min hε₁ (lt_min hε₂ hε₃)) (lt_min hε₄ hε₅),
    lt_min (lt_min hη₁ (lt_min hη₂ hη₃)) (lt_min (lt_min hη₄ hη₅) zero_lt_one),hC,?_⟩
  intro l W hL hWAll hW q ε hq hBulk hε hCutAll hhAll a z ha z₀ hz₀
  have hW₀ := (le_max_left _ _).trans hWAll
  have hCut := hCutAll.trans (min_le_left _ _)
  have hh := hhAll.trans (min_le_left _ _)
  have hW₄ := ((le_max_left _ _).trans (le_max_right _ _)).trans hWAll
  have hW₅ := ((le_max_right _ _).trans (le_max_right _ _)).trans hWAll
  have hε₄' := hCutAll.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₅' := hCutAll.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη₄' := hhAll.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hη₅' := hhAll.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hAspect₁ := hhAll.trans ((min_le_right _ _).trans (min_le_right _ _))
  let X := X[k,l]
  let μ₀ := ginibreFrameNormalizedTrueTangentMeasure k l W q
  let μ := μ₀.restrict (ginibreFrameClippingBox ε)
  let v (x : X) := ginibreFrameActualPrefixDeviation x
  let Q (x : X) := (W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let Z (x : X) := ginibreRingPhysicalGradeZeroIntegral a x z W
  let U (x : X) := (2*(ginibrePhysicalSchurHeight x)^2)^b*Real.exp (A*Q x)
  let E (x : X) := ENNReal.ofReal |(Z x).toReal-Real.exp (-z₀)|
  let G (x : X) := ENNReal.ofReal (U x+1)
  let S : Set X := {x | t<v x ∨ u<Q x}
  have hW' : (0:ℝ)<W := by exact_mod_cast hW
  have hWT : W₁≤W := (le_max_left _ _).trans hW₀
  have hWM : W₂≤W := ((le_max_left _ _).trans (le_max_right _ _)).trans hW₀
  have hWP : W₃≤W := ((le_max_right _ _).trans (le_max_right _ _)).trans hW₀
  have hCutT : ε≤ε₁ := hCut.trans (min_le_left _ _)
  have hCutM : ε≤ε₂ := hCut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCutQ : ε≤ε₃ := hCut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hhT : (l+1:ℝ)/W≤η₁ := hh.trans (min_le_left _ _)
  have hhM : (l+1:ℝ)/W≤η₂ := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhP : (l+1:ℝ)/W≤η₃ := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hP := HP hL hWP hW hhP hq hBulk
  let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure
    (ne_of_gt ((by norm_num : (0:ℝ≥0∞)<2⁻¹).trans_le hP.1)) hP.2
  have hμ : μ univ≤1 := by unfold μ; rw [Measure.restrict_apply_univ]; exact prob_le_one
  have hSTail : μ S≤C₁*ENNReal.ofReal ((l+1:ℝ)/W) := HTail hL hWT hW hq hBulk hε hCutT hhT
  have hQ : Measurable Q := (measurable_ginibreFrameFieldQuartic.comp
    measurable_ginibreFrameClosedTangentField).const_mul _
  have hv : Measurable v := measurable_ginibreFrameActualPrefixDeviation
  have hS : MeasurableSet S := (measurableSet_lt measurable_const hv).union
    (measurableSet_lt measurable_const hQ)
  have hHeight : Measurable (ginibrePhysicalSchurHeight (k:=k) (l:=l)) := by
    unfold ginibrePhysicalSchurHeight
    exact ((((measurable_ginibreFrameActualPrefixDeviation.const_mul _).const_add _).pow_const _).const_mul _)
  have hU : Measurable U := (((hHeight.pow_const _).const_mul _).pow_const _).mul
    (Real.continuous_exp.measurable.comp (hQ.const_mul A))
  have hG : Measurable G := (hU.add_const _).ennreal_ofReal
  have hUM : (∫⁻ x, ENNReal.ofReal ((U x)^2) ∂μ)≤C₂ := by
    refine (lintegral_congr (fun x ↦ ?_)).trans_le (HM hL hWM hW hq hBulk hε hCutM hhM)
    unfold U Q
    rw [mul_pow,← pow_mul,mul_comm b 2,← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hGM : (∫⁻ x, G x^2 ∂μ)≤D := by
    have hOne : (∫⁻ _ : X, ENNReal.ofReal ((1:ℝ)^2) ∂μ)≤1 := by
      rw [one_pow,ENNReal.ofReal_one,lintegral_one]
      exact hμ
    have hEq (x : X) : G x^2=ENNReal.ofReal ((U x+1)^2) := by
      unfold G
      rw [ENNReal.ofReal_pow (by unfold U; positivity)]
    simp_rw [hEq]
    refine (lintegral_pow_add_ginibre_le μ U (fun _ ↦ 1) hU measurable_const
      (fun x ↦ by unfold U; positivity) (fun _ ↦ zero_le_one) 2).trans ?_
    exact mul_le_mul' (by norm_num [D]) (add_le_add hUM hOne)
  have hz₀Pos : 0≤z₀ := by unfold z₀; positivity
  have hCl : ∀ᵐ x ∂μ, x∈ginibreFrameClippingBox ε := ae_restrict_mem (measurableSet_ginibreFrameClippingBox _)
  let F (x : X) := ENNReal.ofReal (K*(B*Real.sqrt (Q x)+Aη*(v x)^2))
  have hF : Measurable F := (((Real.continuous_sqrt.measurable.comp hQ).const_mul B).add
    ((hv.pow_const _).const_mul Aη)).const_mul K |>.ennreal_ofReal
  have hPt : ∀ᵐ x ∂μ, E x≤F x+S.indicator G x := by
    filter_upwards [hCl] with x hx
    have hSmall (i : Fin (l+1)) :
        ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160 := by
      have h := ginibreFrameCoordinateSize_le_clipping hε.le x hx i
      have he := (le_div_iff₀ (by positivity : 0<160*(1+r))).mp hCutQ
      have hS' : r*ε≤1/160 := by nlinarith only [he,hε.le]
      exact h.trans hS'
    by_cases hxS : x∈S
    · rw [indicator_of_mem hxS]
      have hZ : Z x≤ENNReal.ofReal (U x) := by
        have hg := Henv x a z hW' ha hSmall
        rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hg
        simpa only [Z,U,Q,b,mul_assoc,mul_comm (Real.exp _)] using hg
      have hZ' : (Z x).toReal≤U x :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ).trans_eq
          (ENNReal.toReal_ofReal (by unfold U; positivity))
      have hReal : |(Z x).toReal-Real.exp (-z₀)|≤U x+1 := by
        have hz : Real.exp (-z₀)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz₀Pos)
        rw [abs_sub_le_iff]
        exact ⟨by linarith only [hZ',Real.exp_nonneg (-z₀)],
          by linarith only [hz,ENNReal.toReal_nonneg (a:=Z x),show 0≤U x by unfold U; positivity]⟩
      exact (ENNReal.ofReal_le_ofReal hReal).trans le_add_self
    · rw [indicator_of_notMem hxS,add_zero]
      have hvx : v x≤t := le_of_not_gt fun h ↦ hxS (Or.inl h)
      have hQx : Q x≤u := le_of_not_gt fun h ↦ hxS (Or.inr h)
      have hNear₁ : (k+1:ℝ)*v x≤1/128 := by
        have hV := hvx.trans (min_le_left _ _)
        calc
          _ ≤ (k+1:ℝ)*(1/(128*(k+1:ℝ))) := mul_le_mul_of_nonneg_left hV (by positivity)
          _ = _ := by field_simp
      have hNear₂ : B*Real.sqrt (Q x)≤d := by
        refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQx) hB.le).trans_eq ?_
        unfold u
        rw [Real.sqrt_sq (div_nonneg hd.le hB.le)]
        field_simp
      have hNear₃ : 5*(24*(k+1:ℝ)*v x)^2≤d := by
        have hV := hvx.trans (min_le_right _ _)
        have h₁ := (le_div_iff₀ (by positivity : 0<24*(k+1:ℝ))).mp hV
        rw [mul_comm (v x)] at h₁
        have hPos : 0≤24*(k+1:ℝ)*v x := mul_nonneg (by positivity)
          (ginibreFrameActualPrefixDeviation_nonneg x)
        have h₂ := pow_le_pow_left₀ hPos h₁ 2
        rw [Real.sq_sqrt (by positivity)] at h₂
        exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ)≤5)).trans_eq (by ring)
      have h := (Hnear x a z hW' ha hSmall hNear₁ hNear₂ hNear₃ hz₀).2
      refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
      unfold F Aη v Q
      congr 1
      ring
  let h := (l+1:ℝ)/W
  have h₀ : 0≤h := by unfold h; positivity
  have hV := H₄ hL hW₄ hW hq hBulk hε hε₄' hη₄'
  rw [Real.sq_sqrt h₀] at hV
  have hQm := H₅ hL hW₅ hW hη₅' hq hBulk hε hε₅'
  simp only [zero_add,pow_one,ENNReal.ofReal_mul hC₅.le] at hQm
  have hQP (x : X) : 0≤Q x := by unfold Q; positivity [ginibreFrameFieldQuartic_nonneg (ginibreFrameClosedTangentField x)]
  let f (x : X) := ENNReal.ofReal (Real.sqrt (Q x))
  have hf : Measurable f := (Real.continuous_sqrt.measurable.comp hQ).ennreal_ofReal
  have hc : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hf.aemeasurable
    (measurable_const (a:=(1:ℝ≥0∞))).aemeasurable
  have hf₂ (x : X) : (f x)^2=ENNReal.ofReal (Q x) := by
    unfold f
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (hQP x)]
  simp only [Pi.mul_apply,mul_one,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast,
    hf₂,one_pow,lintegral_one,one_div] at hCS
  have hSqrt : (∫⁻ x, f x ∂μ)≤(ENNReal.ofReal C₅)^(1/2:ℝ)*(ENNReal.ofReal h)^(1/2:ℝ) := by
    refine hCS.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hQm (by norm_num))
      (ENNReal.rpow_le_rpow hμ (by norm_num))).trans_eq ?_)
    rw [ENNReal.one_rpow,mul_one,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    norm_num [h]
  have hAspect : ENNReal.ofReal h≤(ENNReal.ofReal h)^(1/2:ℝ) := by
    simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge
      (ENNReal.ofReal_le_one.mpr hAspect₁) (show (1/2:ℝ)≤1 by norm_num)
  have hFbound : (∫⁻ x, F x ∂μ)≤main*(ENNReal.ofReal h)^(1/2:ℝ) := by
    have hEq (x : X) : F x=ENNReal.ofReal K*(ENNReal.ofReal B*f x+
        ENNReal.ofReal Aη*ENNReal.ofReal ((v x)^2)) := by
      unfold F f
      rw [ENNReal.ofReal_mul hK.le,ENNReal.ofReal_add (by positivity) (by unfold Aη; positivity),
        ENNReal.ofReal_mul hB.le,ENNReal.ofReal_mul (by unfold Aη; positivity)]
    simp_rw [hEq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (hf.const_mul _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hSqrt)
      (mul_le_mul' le_rfl (hV.trans (mul_le_mul' le_rfl hAspect))))).trans_eq ?_
    unfold main
    rw [mul_assoc,add_mul]
    simp only [mul_assoc]
  have hTailBound : (∫⁻ x, G x^2 ∂μ)^(1/2:ℝ)*μ S^(1/2:ℝ)≤
      tail*(ENNReal.ofReal h)^(1/2:ℝ) := by
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hGM (by norm_num))
      (ENNReal.rpow_le_rpow hSTail (by norm_num))).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg C₁ _ (by norm_num),← mul_assoc]
  refine (lintegral_le_main_add_squareMoment_tail μ E F G hF hG hS hPt).trans
    ((add_le_add hFbound hTailBound).trans_eq ?_)
  exact (add_mul main tail ((ENNReal.ofReal h)^(1/2:ℝ))).symm

set_option maxHeartbeats 8500000 in
theorem exists_ginibreRingPhysicalGradeZero_integrated_error
    {δ R ζ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (_hζ : 0<ζ) (k : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (l+1:ℝ)/W≤η →
        ∀ (a : ℂ) (z : Fin (k+1) → ℂ), ‖a‖≤1 →
        let z₀ := ((l+1:ℝ)*W)*∑ j, ‖z j-a‖^2
        z₀≤R →
        (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=l) ε,
          ENNReal.ofReal |(ginibreRingPhysicalGradeZeroIntegral a x z W).toReal-Real.exp (-z₀)|
            ∂ginibreFrameNormalizedTrueTangentMeasure k l W q)≤
          ENNReal.ofReal ζ+C*(ENNReal.ofReal ((l+1:ℝ)/W))^(1/2:ℝ) := by
  obtain ⟨W₀,ε₀,η,C,hε,hη,hC,H⟩ := exists_ginibreRingPhysicalGradeZero_integrated_rate (R:=R) hδ hδ' k
  refine ⟨W₀,ε₀,η,C,hε,hη,hC,?_⟩
  intro l W hL hW₀ hW q ε hq hBulk hε' hCut hRatio a z ha z₀ hz₀
  exact (H hL hW₀ hW hq hBulk hε' hCut hRatio a z ha hz₀).trans le_add_self

theorem exists_ginibreRingPhysicalGradeZero_squareMoment
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (l+1:ℝ)/W≤η →
        ∀ (a : ℂ) (z : Fin (k+1) → ℂ), ‖a‖≤1 →
        (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=l) ε,
          ENNReal.ofReal ((ginibreRingPhysicalGradeZeroIntegral a x z W).toReal^2)
            ∂ginibreFrameNormalizedTrueTangentMeasure k l W q)≤C := by
  obtain ⟨A,hA,Henv⟩ := exists_ginibreRingPhysicalGradeZeroIntegral_envelope k
  let b := Fintype.card (FlagLowerEntry (k+1))
  obtain ⟨W₀,ε₁,η,C,hε₁,hη,hC,HM⟩ :=
    exists_lintegral_ginibrePhysicalSchurHeight_exp_moment hδ hδ' k (2*b)
      (show 0≤2*A by positivity)
  let r := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  have hr : 0≤r := Real.sqrt_nonneg _
  let ε₂ := 1/(160*(1+r))
  have hε₂ : 0<ε₂ := by unfold ε₂; positivity
  refine ⟨W₀,min ε₁ ε₂,η,C,lt_min hε₁ hε₂,hη,hC,?_⟩
  intro l W hL hW₀ hW q ε hq hBulk hε hCut hh a z ha
  refine (lintegral_mono_ae ?_).trans (HM hL hW₀ hW hq hBulk hε (hCut.trans (min_le_left _ _)) hh)
  filter_upwards [ae_restrict_mem (measurableSet_ginibreFrameClippingBox ε)] with x hx
  have he := (le_div_iff₀ (by positivity : 0<160*(1+r))).mp (hCut.trans (min_le_right _ _))
  have hSize : r*ε≤1/160 := by nlinarith only [he,hε.le]
  have hSmall (i : Fin (l+1)) := (ginibreFrameCoordinateSize_le_clipping hε.le x hx i).trans hSize
  let U := (2*(ginibrePhysicalSchurHeight x)^2)^b*
    Real.exp (A*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))
  have hU : 0≤U := by unfold U; positivity
  have hZ := Henv x a z (show (0:ℝ)<W by exact_mod_cast hW) ha hSmall
  have h₁ : ginibreRingPhysicalGradeZeroIntegral a x z W≤ENNReal.ofReal U := by
    rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hZ
    simpa only [U,b,mul_comm (Real.exp _)] using hZ
  have h₂ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁).trans_eq (ENNReal.toReal_ofReal hU)
  refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ENNReal.toReal_nonneg h₂ 2)).trans_eq ?_
  unfold U
  rw [mul_pow,← pow_mul,mul_comm b 2,← Real.exp_nat_mul]
  push_cast
  ring_nf

end NHBandPoisson
