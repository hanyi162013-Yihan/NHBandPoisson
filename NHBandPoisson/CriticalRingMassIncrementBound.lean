module

public import NHBandPoisson.CriticalRingMassMoments
public import NHBandPoisson.GaussianTailEvenMoments
public import NHBandPoisson.SquareMomentComparison

/-! The mass-profile mean square increments inherit a linear
bound in the time separation from the reference Gaussian bridge. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NHBandPoisson

def normalizedLogMassIncrement (s t : unitInterval) (f : C(unitInterval, ℝ)) : ℝ :=
  |Real.log (f s)-Real.log (f t)| / Real.sqrt (dist s t)

theorem measurable_normalizedLogMassIncrement (s t : unitInterval) :
    Measurable (normalizedLogMassIncrement s t) :=
  (continuous_abs.measurable.comp ((Real.measurable_log.comp (ContinuousMap.measurable_eval s)).sub
    (Real.measurable_log.comp (ContinuousMap.measurable_eval t)))).div_const _

theorem log_unitIntervalNormalizedExponentialPath_sub (a : ℝ) (f : C(unitInterval, ℝ))
    (s t : unitInterval) :
    Real.log (unitIntervalNormalizedExponentialPath a f s) -
      Real.log (unitIntervalNormalizedExponentialPath a f t) = a*(f s-f t) := by
  let d := unitIntervalPathMean (exponentialPath a f)
  have hd := unitIntervalPathMean_exponentialPath_pos a f
  change Real.log (d⁻¹*Real.exp (a*f s))-Real.log (d⁻¹*Real.exp (a*f t)) = _
  rw [Real.log_mul (inv_pos.mpr hd).ne' (Real.exp_pos _).ne',
    Real.log_mul (inv_pos.mpr hd).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
  ring

theorem measureReal_normalizedLogMassIncrement_reference_tail {a : ℝ} (ha : 0 < a)
    {s t : unitInterval} (hst : s ≠ t) {x : ℝ} (hx : 0 ≤ x) :
    let Q := ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ))
    Q.real {f | x < normalizedLogMassIncrement s t f} ≤ 2*Real.exp (-(1/(3*a^2))*x^2) := by
  intro Q
  let X := C(unitInterval, ℝ)
  let G := unitIntervalNormalizedExponentialPath a
  let P := (quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one : Measure X)
  let d := dist s t
  let z := x*Real.sqrt d/a
  have hd : 0 < d := dist_pos.mpr hst
  have hz : 0 ≤ z := div_nonneg (mul_nonneg hx (Real.sqrt_nonneg _)) ha.le
  have hG : Measurable G := (continuous_unitIntervalNormalizedExponentialPath a).measurable
  have hQ : Q = P.map G := by
    unfold Q P quadraticRingCenteredBridgeLaw
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hG unitIntervalCenteredPath.continuous.measurable]
    congr 1
    exact (funext (unitIntervalNormalizedExponentialPath_centered_eq a)).symm
  have hA : MeasurableSet {f : X | x < normalizedLogMassIncrement s t f} :=
    measurableSet_lt measurable_const (measurable_normalizedLogMassIncrement s t)
  have hE : G ⁻¹' {f : X | x < normalizedLogMassIncrement s t f} = {f | z < |f s-f t|} := by
    ext f
    change x < |Real.log (G f s)-Real.log (G f t)| / Real.sqrt d ↔ z < |f s-f t|
    rw [log_unitIntervalNormalizedExponentialPath_sub,abs_mul,abs_of_pos ha,
      lt_div_iff₀ (Real.sqrt_pos.mpr hd)]
    rw [mul_comm a]
    exact (div_lt_iff₀ ha).symm
  rw [hQ,map_measureReal_apply hG hA,hE]
  have h := measureReal_abs_gt_le_of_subgaussian
    (hasSubgaussianMGF_quadraticRingCenteredBridge_eval_sub le_rfl zero_lt_one s t) hz
  rw [Real.coe_toNNReal _ (by exact div_nonneg dist_nonneg (by norm_num))] at h
  have he : -z^2/(2*(dist s t/(2*(1-(0:ℝ))/3))) = -(1/(3*a^2))*x^2 := by
    unfold z
    simp only [sub_zero,mul_one,div_pow,mul_pow,Real.sq_sqrt hd.le]
    change -(x^2*d/a^2)/(2*(d/(2/3))) = _
    field_simp [ha.ne',hd.ne']
  simpa only [he,P] using h

theorem exists_uniform_integral_normalizedLogMassIncrement_evenPow_le (p : ℕ) {a C : ℝ}
    (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E)) :
    ∃ K > (0:ℝ), ∀ s t : unitInterval,
      Integrable (fun f ↦ (normalizedLogMassIncrement s t f)^(p*2)) (R : Measure C(unitInterval, ℝ)) ∧
      (∫ f, (normalizedLogMassIncrement s t f)^(p*2) ∂(R : Measure C(unitInterval, ℝ))) ≤ K := by
  let c : ℝ := 1/(6*a^2)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨K,hK,hEven⟩ := exists_integral_evenPow_le_of_gaussianTail
    (C := C*Real.sqrt 2) hc le_rfl p
  refine ⟨K,hK,?_⟩
  intro s t
  let μ := (R : Measure C(unitInterval, ℝ))
  let F := normalizedLogMassIncrement s t
  have hF : Measurable F := measurable_normalizedLogMassIncrement s t
  have hTail (x : ℝ) (hx : 0 ≤ x) : μ.real {f | x < F f} ≤ C*Real.sqrt 2*Real.exp (-c*x^2) := by
    by_cases hst : s = t
    · subst t
      simpa [F, normalizedLogMassIncrement, not_lt.mpr hx] using
        (by positivity : (0:ℝ) ≤ C*Real.sqrt 2*Real.exp (-c*x^2))
    refine (hComp _ (measurableSet_lt measurable_const hF)).trans ?_
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (measureReal_normalizedLogMassIncrement_reference_tail ha hst hx)) hC.le).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    unfold c
    have hE : Real.exp (-(1/(3*a^2))*x^2) = (Real.exp (-(1/(6*a^2))*x^2))^2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
      ring
    rw [hE,Real.sqrt_sq (Real.exp_nonneg _),mul_assoc]
  exact hEven μ hF.aemeasurable
    (ae_of_all _ fun f ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hTail

theorem exists_uniform_integral_normalizedLogMassIncrement_fourth_le {a C : ℝ}
    (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E)) :
    ∃ K > (0:ℝ), ∀ s t : unitInterval,
      Integrable (fun f ↦ (normalizedLogMassIncrement s t f)^4) (R : Measure C(unitInterval, ℝ)) ∧
      (∫ f, (normalizedLogMassIncrement s t f)^4 ∂(R : Measure C(unitInterval, ℝ))) ≤ K := by
  simpa using exists_uniform_integral_normalizedLogMassIncrement_evenPow_le 2 ha hC R hComp

theorem abs_sub_le_mul_abs_log_sub {x y M : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxM : x ≤ M) (hyM : y ≤ M) :
    |x-y| ≤ M*|Real.log x-Real.log y| := by
  rcases le_total y x with h | h
  · have hLog := Real.log_le_log hy h
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr hLog)]
    have h₁ := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne',div_sub_one hx.ne'] at h₁
    have h₂ := (le_div_iff₀ hx).mp h₁
    have h₃ : x-y ≤ x*(Real.log x-Real.log y) := by linarith only [h₂]
    exact h₃.trans (mul_le_mul_of_nonneg_right hxM (sub_nonneg.mpr hLog))
  · have hLog := Real.log_le_log hx h
    rw [abs_sub_comm x y,abs_sub_comm (Real.log x) (Real.log y),
      abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr hLog)]
    have h₁ := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne',div_sub_one hy.ne'] at h₁
    have h₂ := (le_div_iff₀ hy).mp h₁
    have h₃ : y-x ≤ y*(Real.log y-Real.log x) := by linarith only [h₂]
    exact h₃.trans (mul_le_mul_of_nonneg_right hyM (sub_nonneg.mpr hLog))

theorem exists_uniform_integral_abs_massIncrement_pow_le_of_reference_comparison
    (p : ℕ) {a C : ℝ}
    (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E)) :
    ∃ M > (0:ℝ), ∀ s t : unitInterval,
      Integrable (fun f ↦ |f s-f t|^p) (R : Measure C(unitInterval, ℝ)) ∧
      (∫ f, |f s-f t|^p ∂(R : Measure C(unitInterval, ℝ))) ≤ M*(Real.sqrt (dist s t))^p := by
  by_cases hp : p = 0
  · subst p
    exact ⟨1, zero_lt_one, fun s t ↦ by simp⟩
  let X := C(unitInterval, ℝ)
  let μ := (R : Measure X)
  let F (f : X) := ‖f‖^p
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp (p*2)).1
  have hFLp : MemLp F 2 μ := by
    apply (memLp_two_iff_integrable_sq (continuous_norm.fun_pow p).aestronglyMeasurable).mpr
    simpa only [F,← pow_mul] using hN
  obtain ⟨K,hK,hMom⟩ := exists_uniform_integral_normalizedLogMassIncrement_evenPow_le p ha hC R hComp
  let D := Real.sqrt (∫ f, (F f)^2 ∂μ)*Real.sqrt K
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨1+D,by linarith,?_⟩
  intro s t
  by_cases h : s=t
  · subst t
    simp [hp]
  have hd : 0 < dist s t := dist_pos.mpr h
  let Y (f : X) := (normalizedLogMassIncrement s t f)^p
  have hYLp : MemLp Y 2 μ := by
    apply (memLp_two_iff_integrable_sq ((measurable_normalizedLogMassIncrement s t).pow_const p).aestronglyMeasurable).mpr
    simpa only [Y,← pow_mul] using (hMom s t).1
  have hPos : ∀ᵐ f ∂μ, 0 < f s ∧ 0 < f t := by
    have hA : MeasurableSet {f : X | 0 < f s ∧ 0 < f t} :=
      (measurableSet_lt measurable_const (ContinuousMap.measurable_eval s)).inter
        (measurableSet_lt measurable_const (ContinuousMap.measurable_eval t))
    apply (absolutelyContinuous_of_measureReal_le_sqrt hComp).ae_le
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (continuous_unitIntervalNormalizedExponentialPath a).measurable.aemeasurable hA).mpr
      (ae_of_all _ fun f ↦ ⟨unitIntervalNormalizedExponentialPath_pos a f s,unitIntervalNormalizedExponentialPath_pos a f t⟩)
  have hLe : ∀ᵐ f ∂μ, |f s-f t|^p ≤ (Real.sqrt (dist s t))^p*(F f*Y f) := by
    filter_upwards [hPos] with f hf
    have hB (u : unitInterval) : f u ≤ ‖f‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm u)
    have hn := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_mul_abs_log_sub hf.1 hf.2 (hB s) (hB t)) p
    rw [mul_pow] at hn
    refine hn.trans_eq ?_
    dsimp [F,Y,normalizedLogMassIncrement]
    rw [div_pow]
    field_simp [(Real.sqrt_pos.mpr hd).ne']
  have hProd := hFLp.integrable_mul hYLp
  have hI : Integrable (fun f : X ↦ |f s-f t|^p) μ := by
    apply (hProd.const_mul ((Real.sqrt (dist s t))^p)).mono'
      (((continuous_eval_const s).sub (continuous_eval_const t)).abs.fun_pow p).aestronglyMeasurable
    filter_upwards [hLe] with f hf
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    exact hf
  have hCS := integral_mul_norm_le_sqrt_integral_sq hFLp hYLp
  have hProdBound : (∫ f, F f*Y f ∂μ) ≤ D := by
    have hEq (f : X) : ‖F f‖*‖Y f‖ = F f*Y f := by
      have hF₀ : 0 ≤ F f := by
        dsimp [F,X]
        positivity
      have hY₀ : 0 ≤ Y f := pow_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) p
      rw [Real.norm_of_nonneg hF₀, Real.norm_of_nonneg hY₀]
    simp_rw [hEq] at hCS
    refine hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    simpa only [Y,← pow_mul] using (hMom s t).2
  refine ⟨hI, (integral_mono_ae hI (hProd.const_mul _) hLe).trans ?_⟩
  rw [integral_const_mul]
  rw [mul_comm (1+D)]
  exact mul_le_mul_of_nonneg_left (hProdBound.trans (le_add_of_nonneg_left zero_le_one))
    (pow_nonneg (Real.sqrt_nonneg _) _)


theorem exists_uniform_integral_massIncrementSq_le_dist_of_reference_comparison {a C : ℝ}
    (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E)) :
    ∃ M > (0:ℝ), ∀ s t : unitInterval,
      (∫ f, (f s-f t)^2 ∂(R : Measure C(unitInterval, ℝ))) ≤ M*dist s t := by
  obtain ⟨M,hM,h⟩ := exists_uniform_integral_abs_massIncrement_pow_le_of_reference_comparison 2 ha hC R hComp
  refine ⟨M,hM,fun s t ↦ ?_⟩
  simpa only [sq_abs, Real.sq_sqrt dist_nonneg] using (h s t).2


end NHBandPoisson
