module

public import NHBandPoisson.CriticalRingLocalIncrementMomentBound
public import NHBandPoisson.CriticalRingExpectedFourierEnergy
public import NHBandPoisson.CriticalRingWeakLimitComparison
public import NHBandPoisson.WeakMeasureUniformMoment

/-! All rescaled absolute increment moments converge jointly with
bounded nonnegative continuous tests of the full profile. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)

theorem integrable_and_integral_circleMassTangentJointLaw_abs_pow_mul
    (P : ProbabilityMeasure Profile) (a : ℝ) (t : UnitAddCircle) (p : ℕ)
    (φ : BoundedContinuousFunction Profile ℝ)
    (hN : Integrable (fun f : Profile ↦ ‖f‖^p) (P : Measure Profile)) :
    let S := (circleMassTangentJointLaw P a t : Measure (Profile × ℝ))
    Integrable (fun w ↦ φ w.1*|w.2|^p) S ∧
      (∫ w, φ w.1*|w.2|^p ∂S) = (∫ f, φ f*|a*Real.sqrt (3/2)*f t|^p ∂(P : Measure Profile))*
        (∫ z, |z|^p ∂gaussianReal 0 1) := by
  intro S
  let μ := (P : Measure Profile)
  let ν := gaussianReal 0 1
  let B (w : Profile × ℝ) := (w.1,circleMassTangent a t w)
  let F (w : Profile × ℝ) := φ w.1*|w.2|^p
  let c := a*Real.sqrt (3/2)
  let A (f : Profile) := φ f*|c*f t|^p
  let D (z : ℝ) := |z|^p
  have hB : Measurable B := (continuous_fst.prodMk (continuous_circleMassTangent a t)).measurable
  have hF : Continuous F := (φ.continuous.comp continuous_fst).mul (continuous_snd.abs.fun_pow p)
  have hA : Continuous A := φ.continuous.mul (((continuous_eval_const t).const_mul c).abs.fun_pow p)
  have hI : Integrable A μ := by
    refine (hN.const_mul (‖φ‖*|c|^p)).mono' hA.measurable.aestronglyMeasurable (ae_of_all _ fun f ↦ ?_)
    change ‖φ f*|c*f t|^p‖ ≤ (‖φ‖*|c|^p)*‖f‖^p
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),abs_mul,mul_pow,mul_assoc]
    exact mul_le_mul (φ.norm_coe_le_norm f)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm t) _) (pow_nonneg (abs_nonneg _) _))
      (by positivity) (norm_nonneg _)
  have hD : Integrable D ν := by
    have hL : MemLp (id : ℝ → ℝ) (p:ℝ≥0∞) ν := memLp_id_gaussianReal p
    simpa only [D,id_eq,Real.norm_eq_abs] using hL.integrable_norm_pow'
  have hRead : F ∘ B = fun w ↦ A w.1*D w.2 := by
    funext w
    change φ w.1*|w.1 t*(a*(Real.sqrt (3/2)*w.2))|^p = φ w.1*|c*w.1 t|^p*|w.2|^p
    have he : w.1 t*(a*(Real.sqrt (3/2)*w.2)) = (c*w.1 t)*w.2 := by unfold c; ring
    rw [he,abs_mul,mul_pow]
    exact (mul_assoc _ _ _).symm
  have hSI : Integrable F S := by
    change Integrable F ((μ.prod ν).map B)
    exact (integrable_map_measure hF.measurable.aestronglyMeasurable hB.aemeasurable).mpr
      (hRead.symm ▸ hI.mul_prod hD)
  have hSL : (∫ w, F w ∂S) = (∫ f, A f ∂μ)*(∫ z, D z ∂ν) := by
    change (∫ w, F w ∂(μ.prod ν).map B) = _
    rw [integral_map hB.aemeasurable hF.measurable.aestronglyMeasurable]
    change (∫ w, (F ∘ B) w ∂μ.prod ν) = _
    rw [hRead,integral_prod_mul]
  exact ⟨hSI,hSL⟩

theorem tendsto_integral_circleMassRescaledIncrement_abs_pow_mul
    (p : ℕ) {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hReflect : (R.map ringPeriodicPath).map circleMassReflect = R.map ringPeriodicPath)
    (hStat : ∀ t : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate t) = R.map ringPeriodicPath)
    (t : UnitAddCircle) (φ : BoundedContinuousFunction Profile ℝ) (hφ : ∀ f, 0 ≤ φ f) :
    let P := (R.map ringPeriodicPath : Measure Profile)
    Tendsto (fun h : ℝ ↦ ∫ f, φ f*|circleMassRescaledIncrement t h f|^p ∂P) (𝓝[≠] (0:ℝ))
      (𝓝 ((∫ f, φ f*|a*Real.sqrt (3/2)*f t|^p ∂P)*(∫ z, |z|^p ∂gaussianReal 0 1))) := by
  intro P
  let Q := R.map ringPeriodicPath
  let F (w : Profile × ℝ) := φ w.1*|w.2|^p
  let S := circleMassTangentJointLaw Q a t
  have hF : Continuous F := (φ.continuous.comp continuous_fst).mul (continuous_snd.abs.fun_pow p)
  have hF₀ (w : Profile × ℝ) : 0 ≤ F w := mul_nonneg (hφ _) (pow_nonneg (abs_nonneg _) _)
  have hN : Integrable (fun f : Profile ↦ ‖f‖^p) P :=
    integrable_norm_pow_map_ringPeriodicPath R p
      (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp p).1
  obtain ⟨hSI,hSL⟩ := integrable_and_integral_circleMassTangentJointLaw_abs_pow_mul Q a t p φ hN
  change Integrable F (S : Measure (Profile × ℝ)) at hSI
  change (∫ w, F w ∂(S : Measure (Profile × ℝ))) = _ at hSL
  rw [← hSL]
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro h hh
  let U (n : ℕ) := circleMassRescaledIncrementJointLaw Q t (h n)
  let E (n : ℕ) (f : Profile) := (f,circleMassRescaledIncrement t (h n) f)
  have hE (n : ℕ) : Measurable (E n) :=
    (continuous_id.prodMk (continuous_circleMassRescaledIncrement _ _)).measurable
  have hSmall : ∀ᶠ n in atTop, 0 < |h n| ∧ |h n| < 1 := by
    have h₀ := (tendsto_nhdsWithin_iff.mp hh).2
    have h₁ : Tendsto (fun n ↦ |h n|) atTop (𝓝 0) := by
      have ht := (tendsto_nhdsWithin_iff.mp hh).1
      have hAbs : Tendsto (fun n ↦ |h n|) atTop (𝓝 |(0:ℝ)|) := (continuous_abs.tendsto (0:ℝ)).comp ht
      rwa [abs_zero] at hAbs
    filter_upwards [h₀,h₁.eventually (Iio_mem_nhds zero_lt_one)] with n hn hv
    exact ⟨abs_pos.mpr (by simpa only [mem_compl_iff,mem_singleton_iff] using hn),hv⟩
  obtain ⟨_,_,hMom⟩ := exists_uniform_integral_circleMassRescaledIncrement_pow_le p ha hC R hComp hLoop hStat
  obtain ⟨N,_,hSq⟩ := exists_uniform_integral_circleMassRescaledIncrement_pow_le (2*p) ha hC R hComp hLoop hStat
  have hUI : ∀ᶠ n in atTop, Integrable F (U n : Measure (Profile × ℝ)) := by
    filter_upwards [hSmall] with n hn
    change Integrable F (P.map (E n))
    apply (integrable_map_measure hF.measurable.aestronglyMeasurable (hE n).aemeasurable).mpr
    refine ((hMom t hn.1 hn.2).1.const_mul ‖φ‖).mono'
      (hF.measurable.comp (hE n)).aestronglyMeasurable (ae_of_all _ fun f ↦ ?_)
    change ‖φ f*|circleMassRescaledIncrement t (h n) f|^p‖ ≤ ‖φ‖*|circleMassRescaledIncrement t (h n) f|^p
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm f) (by positivity)
  have hUB : ∀ᶠ n in atTop,
      Integrable (fun w ↦ (F w)^2) (U n : Measure (Profile × ℝ)) ∧
      (∫ w, (F w)^2 ∂(U n : Measure (Profile × ℝ))) ≤ ‖φ‖^2*N := by
    filter_upwards [hSmall] with n hn
    let V (f : Profile) := (F (E n f))^2
    let W (f : Profile) := ‖φ‖^2*|circleMassRescaledIncrement t (h n) f|^(2*p)
    have hV : Continuous V := (hF.comp (continuous_id.prodMk (continuous_circleMassRescaledIncrement _ _))).fun_pow _
    have hLe (f : Profile) : V f ≤ W f := by
      unfold V W
      change (φ f*|circleMassRescaledIncrement t (h n) f|^p)^2 ≤ _
      rw [mul_pow,← pow_mul,mul_comm p 2]
      have hφ' : φ f ≤ ‖φ‖ := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm f)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hφ _) hφ' 2) (by positivity)
    have hW : Integrable W P := (hSq t hn.1 hn.2).1.const_mul _
    have hVI : Integrable V P := hW.mono' hV.measurable.aestronglyMeasurable
      (ae_of_all _ fun f ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hLe f)
    change Integrable _ (P.map (E n)) ∧ (∫ w, (F w)^2 ∂P.map (E n)) ≤ _
    refine ⟨(integrable_map_measure (hF.fun_pow 2).measurable.aestronglyMeasurable
      (hE n).aemeasurable).mpr hVI,?_⟩
    rw [integral_map (hE n).aemeasurable (hF.fun_pow 2).measurable.aestronglyMeasurable]
    calc
      _ ≤ ∫ f, W f ∂P := integral_mono hVI hW hLe
      _ ≤ _ := by unfold W; rw [integral_const_mul]
                  exact mul_le_mul_of_nonneg_left (hSq t hn.1 hn.2).2 (sq_nonneg _)
  have hT := (tendsto_circleMassRescaledIncrementJointLaw_at_site_nhdsNE a hLoop
    (absolutelyContinuous_of_measureReal_le_sqrt hComp) hReflect hStat t).comp hh
  have hLimit := tendsto_integral_of_weakProbability_of_eventually_integrable_and_square_bound
    hT hF hF₀ hSI hUI hUB
  refine hLimit.congr fun n ↦ ?_
  change (∫ w, F w ∂P.map (E n)) = ∫ f, φ f*|circleMassRescaledIncrement t (h n) f|^p ∂P
  rw [integral_map (hE n).aemeasurable hF.measurable.aestronglyMeasurable]

theorem tendsto_integral_ringWindow_circleMassRescaledIncrement_abs_pow_mul_of_critical_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ρ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (left : Bool) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    (p : ℕ) (t : UnitAddCircle) (φ : BoundedContinuousFunction Profile ℝ) (hφ : ∀ f, 0 ≤ φ f) :
    let P := (R.map ringPeriodicPath : Measure Profile)
    Tendsto (fun h : ℝ ↦ ∫ f, φ f*|circleMassRescaledIncrement t h f|^p ∂P) (𝓝[≠] (0:ℝ))
      (𝓝 ((∫ f, φ f*|Real.sqrt ρ*Real.sqrt (3/2)*f t|^p ∂P)*(∫ z, |z|^p ∂gaussianReal 0 1))) := by
  obtain ⟨C,hC,_,_,hComp⟩ := exists_comparison_ringWindowScaledMassProbability_of_weakLimit
    m k hk hK hWidth hρ.le hRatio r hr hr' hRadius left U hU hSub hCount hWeak
  have hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1 :=
    Eventually.of_forall fun n z hz ↦ (hSub n z hz).trans (hr' n)
  exact tendsto_integral_circleMassRescaledIncrement_abs_pow_mul p (Real.sqrt_pos.mpr hρ) hC R
    (fun E hE ↦ (hComp E hE).1)
    (ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak)
    (ringWindowScaledMassProbability_weakLimit_circleLaw_reflect m k hk hK left U hU hBulk hCount hWeak)
    (ringWindowScaledMassProbability_weakLimit_circleLaw_translate m k hk hK left U hU hBulk hCount hWeak) t φ hφ

end NHBandPoisson
