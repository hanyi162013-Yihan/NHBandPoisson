module

public import NHBandPoisson.CrossoverSchurWeightedSmallEvents
public import NHBandPoisson.CrossoverBoundedTubeMarkedReplacement
public import NHBandPoisson.GaussianRowWeightStability
public import NHBandPoisson.CrossoverClippedInsertionMean

/-! A vanishing error in measure with a bounded square moment gives a
vanishing mean on a varying sequence of finite reference measures. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 3600000 in
theorem tendsto_lintegral_crossoverMovingMark_of_measure_square_bound
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) (f : ∀ n,Ω n→ℝ≥0∞)
    (hf : ∀ n,Measurable (f n))
    {M K : ℝ≥0∞} (hM : M≠⊤) (hK : K≠⊤)
    (hMass : ∀ᶠ n in atTop,μ n univ≤M)
    (hSq : ∀ᶠ n in atTop,(∫⁻ x,(f n x)^2 ∂μ n)≤K)
    (hProb : ∀ e>0,Tendsto (fun n ↦ μ n {x | e<f n x}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ x,f n x ∂μ n) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun d hd ↦ ?_
  obtain ⟨p,_,hp,hpd⟩ := ENNReal.lt_iff_exists_real_btwn.mp hd
  have hp₀ := ENNReal.ofReal_pos.mp hp
  let r := p/(M.toReal+1)
  have hr : 0<r := by unfold r; positivity
  let A n : Set (Ω n) := {x | ENNReal.ofReal r<f n x}
  have hA n : MeasurableSet (A n) := measurableSet_lt measurable_const (hf n)
  have hSmall : ENNReal.ofReal r*M≤ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_toReal hM,← ENNReal.ofReal_mul hr.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      r*M.toReal≤r*(M.toReal+1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _=p := div_mul_cancel₀ _ (by positivity)
  let C := K^(1/2:ℝ)
  have hC : C≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK
  have hTail₀ := hProb (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr)
  have hTail : Tendsto (fun n ↦ ENNReal.ofReal p+C*(μ n (A n))^(1/2:ℝ))
      atTop (𝓝 (ENNReal.ofReal p)) := by
    have hPow := (ENNReal.continuous_rpow_const (y:=1/2)).continuousAt.tendsto.comp hTail₀
    have h := (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp hPow
    simp only [Function.comp_apply,ENNReal.zero_rpow_of_pos (by norm_num : 0<(1/2:ℝ)),mul_zero] at h
    simpa only [add_zero,Function.comp_apply,A] using tendsto_const_nhds.add h
  filter_upwards [hMass,hSq,hTail.eventually_le_const hpd] with n hMass hSq hTail
  have hLarge : (∫⁻ x in A n,f n x ∂μ n)≤C*(μ n (A n))^(1/2:ℝ) := by
    have h := lintegral_mul_le_of_square_bounds ((μ n).restrict (A n)) (hf n)
      (measurable_const (a := (1:ℝ≥0∞)))
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hSq) (H:=μ n (A n)) (by simp)
    simpa only [mul_one] using h
  have hCompl : (∫⁻ x in (A n)ᶜ,f n x ∂μ n)≤ENNReal.ofReal p := by
    refine (setLIntegral_mono' (hA n).compl (fun x hx ↦ le_of_not_gt hx)).trans ?_
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact (mul_le_mul' le_rfl ((measure_mono (subset_univ _)).trans hMass)).trans hSmall
  rw [← lintegral_add_compl _ (hA n)]
  exact ((add_le_add hLarge hCompl).trans_eq (add_comm _ _)).trans hTail

set_option maxHeartbeats 4100000 in
theorem eventually_integrable_and_tendsto_integral_crossoverWeightedMovingMark_sub
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) (E : ∀ n,Set (Ω n)) (hE : ∀ n,MeasurableSet (E n))
    (A D T : ∀ n,Ω n→ℂ)
    (hA : ∀ n,Measurable (A n)) (hD : ∀ n,Measurable (D n)) (hT : ∀ n,Measurable (T n))
    {M K : ℝ≥0∞} (hM : M≠⊤) (hK : K≠⊤)
    (hMass : ∀ᶠ n in atTop,μ n univ≤M)
    (hSq : ∀ᶠ n in atTop,(∫⁻ x,‖A n x‖ₑ^2 ∂μ n)≤K) {C : ℝ} (hC : 0≤C)
    (hBound : ∀ᶠ n in atTop,∀ x∈E n,‖D n x‖≤C ∧ ‖T n x‖≤C)
    (hProb : ∀ ε>0,Tendsto (fun n ↦ μ n {x | x∈E n ∧ ε<‖D n x-T n x‖}) atTop (𝓝 0)) :
    (∀ᶠ n in atTop,IntegrableOn (fun x ↦ A n x*D n x) (E n) (μ n) ∧
      IntegrableOn (fun x ↦ A n x*T n x) (E n) (μ n)) ∧
    Tendsto (fun n ↦ (∫ x in E n,A n x*D n x ∂μ n)-(∫ x in E n,A n x*T n x ∂μ n))
      atTop (𝓝 0) := by
  let ν n := (μ n).restrict (E n)
  let f n (x : Ω n) := ‖D n x-T n x‖ₑ
  have hf n : Measurable (f n) := ((hD n).sub (hT n)).enorm
  have hν : ∀ᶠ n in atTop,ν n univ≤M := hMass.mono fun n hn ↦ (Measure.restrict_le_self _).trans hn
  have hF := tendsto_lintegral_crossoverMovingMark_of_measure_square_bound ν
    (fun n x ↦ (f n x)^2) (fun n ↦ (hf n).pow_const 2) hM
      (K:=((ENNReal.ofReal (C+C))^2)^2*M)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hM) hν ?_ ?_
  · have hUpper : Tendsto (fun n ↦ K^(1/2:ℝ)*(∫⁻ x,(f n x)^2 ∂ν n)^(1/2:ℝ))
        atTop (𝓝 0) := by
      have h := (ENNReal.continuous_rpow_const (y:=1/2)).continuousAt.tendsto.comp hF
      have hTop : K^(1/2:ℝ)≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK
      have h' := (ENNReal.continuous_const_mul hTop).continuousAt.tendsto.comp h
      simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : 0<(1/2:ℝ)),mul_zero] using h'
    have hI : ∀ᶠ n in atTop,IntegrableOn (fun x ↦ A n x*D n x) (E n) (μ n) ∧
        IntegrableOn (fun x ↦ A n x*T n x) (E n) (μ n) := by
      filter_upwards [hν,hSq,hBound] with n hm hs hb
      let : IsFiniteMeasure (ν n) := ⟨hm.trans_lt hM.lt_top⟩
      have hAi : Integrable (A n) (ν n) := by
        refine ⟨(hA n).aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
        apply lt_of_le_of_lt (b:=K^(1/2:ℝ)*M^(1/2:ℝ))
        · have h := lintegral_mul_le_of_square_bounds (ν n) (hA n).enorm
            (measurable_const (a:=(1:ℝ≥0∞)))
            ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hs) (H:=M) (by simpa using hm)
          simpa only [mul_one] using h
        · exact ENNReal.mul_lt_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK).lt_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM).lt_top
      refine ⟨(hAi.norm.const_mul C).mono' ((hA n).mul (hD n)).aestronglyMeasurable ?_,
        (hAi.norm.const_mul C).mono' ((hA n).mul (hT n)).aestronglyMeasurable ?_⟩
      · filter_upwards [ae_restrict_mem (hE n)] with x hx
        rw [norm_mul,mul_comm C]
        exact mul_le_mul_of_nonneg_left (hb x hx).1 (norm_nonneg _)
      · filter_upwards [ae_restrict_mem (hE n)] with x hx
        rw [norm_mul,mul_comm C]
        exact mul_le_mul_of_nonneg_left (hb x hx).2 (norm_nonneg _)
    refine ⟨hI,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hUpper)
    filter_upwards [hI,hSq,hUpper.eventually_lt_const (show (0:ℝ≥0∞)<1 by norm_num)] with n hn hs hUpperₙ
    rw [← integral_sub hn.1 hn.2]
    simp only [← mul_sub]
    refine (norm_integral_le_lintegral_norm _).trans
      (ENNReal.toReal_mono (hUpperₙ.trans_le le_top).ne ?_)
    simp only [ofReal_norm,enorm_mul]
    exact lintegral_mul_le_of_square_bounds (ν n) (hA n).enorm (hf n)
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hs) le_rfl
  · filter_upwards [hMass,hBound] with n hm hb
    refine (setLIntegral_mono' (g:=fun _ ↦ ((ENNReal.ofReal (C+C))^2)^2)
      (hE n) (fun x hx ↦ ?_)).trans ?_
    · apply pow_le_pow_left'
      apply pow_le_pow_left'
      unfold f
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ((add_le_add (hb x hx).1 (hb x hx).2).trans_eq (by ring)))
    · rw [lintegral_const,Measure.restrict_apply_univ]
      exact mul_le_mul' le_rfl ((measure_mono (subset_univ _)).trans hm)
  · intro ε hε
    obtain ⟨r,_,hr,hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    let s := min 1 r/2
    have hs : 0<s := half_pos (lt_min zero_lt_one (ENNReal.ofReal_pos.mp hr))
    have hsr : ENNReal.ofReal s≤1 ∧ ENNReal.ofReal s≤ENNReal.ofReal r := by
      have h := half_le_self (lt_min zero_lt_one (ENNReal.ofReal_pos.mp hr)).le
      constructor
      · rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (h.trans (min_le_left _ _))
      · exact ENNReal.ofReal_le_ofReal (h.trans (min_le_right _ _))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hProb s hs)
      (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ ?_)
    have hmeas : MeasurableSet {x | ε<(f n x)^2} :=
      measurableSet_lt measurable_const ((hf n).pow_const 2)
    rw [Measure.restrict_apply hmeas]
    apply measure_mono
    rintro x ⟨hx,hxE⟩
    refine ⟨hxE,?_⟩
    by_contra! hx₀
    have hn : f n x≤ENNReal.ofReal s := by
      unfold f
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx₀
    have h₂ := pow_le_pow_left' hn 2
    have h₃ : (ENNReal.ofReal s)^2≤ENNReal.ofReal r := by
      rw [pow_two]
      exact ((mul_le_mul' hsr.1 hsr.2).trans_eq (one_mul _))
    exact (not_lt_of_ge (h₂.trans (h₃.trans hrε.le))) hx

theorem crossoverComplexClip_exp_real_eq (u : ℝ) :
    crossoverComplexClip 1 zero_lt_one (Real.exp u:ℂ)=(Real.exp (min u 0):ℂ) := by
  have hN : ‖(Real.exp u:ℂ)‖=Real.exp u := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  by_cases hu : u≤0
  · rw [min_eq_left hu]
    exact crossoverComplexClip_eq_self_of_norm_le _ (hN.trans_le (Real.exp_le_one_iff.mpr hu))
  · have hx : 1<Real.exp u := Real.one_lt_exp_iff.mpr (lt_of_not_ge hu)
    rw [min_eq_right (le_of_not_ge hu),Real.exp_zero,Complex.ofReal_one]
    change (1/max 1 ‖(Real.exp u:ℂ)‖) • (Real.exp u:ℂ)=1
    rw [hN,max_eq_right hx.le,one_div,Complex.real_smul,Complex.ofReal_inv]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

theorem norm_crossoverComplexClip_exp_real_sub_le (u v : ℝ) :
    ‖crossoverComplexClip 1 zero_lt_one (Real.exp u:ℂ)-
      crossoverComplexClip 1 zero_lt_one (Real.exp v:ℂ)‖≤|u-v| := by
  rw [crossoverComplexClip_exp_real_eq,crossoverComplexClip_exp_real_eq,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  refine (abs_exp_sub_exp_le_of_nonpos (min_le_right u 0) (min_le_right v 0)).trans ?_
  have h := lipschitzWith_min.dist_le_mul (u,0) (v,0)
  simpa only [Prod.dist_eq,dist_self,max_eq_left (abs_nonneg (u-v)),NNReal.coe_one,one_mul,
    Real.dist_eq] using h

end NHBandPoisson
