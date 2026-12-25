module

public import NHBandPoisson.CircleMassMeanIncrementEnergy
public import Mathlib.Analysis.Normed.Group.Tannery

/-! A positive dyadic mass variation excludes summability of the
expected Fourier energies weighted by the absolute frequency. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem re_fourier_unitAddCircle_coe (j : ℤ) (x : ℝ) :
    (fourier j (x:UnitAddCircle)).re = Real.cos ((2*Real.pi*(j:ℝ))*x) := by
  rw [fourier_coe_apply,Complex.ofReal_one,div_one]
  have he : 2*(Real.pi:ℂ)*Complex.I*(j:ℂ)*(x:ℂ) =
      Complex.I*((2*Real.pi*(j:ℝ)*x:ℝ):ℂ) := by
    push_cast
    ring
  rw [he,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  simp

theorem hasSum_fourier_covarianceDrop_cos
    {w : ℤ → ℝ} {K : C(UnitAddCircle, ℂ)}
    (hSeries : HasSum (fun j : ℤ ↦ (w j:ℂ) • fourier j) K) (t : ℝ) :
    HasSum (fun j : ℤ ↦ (1-Real.cos (2*Real.pi*(j:ℝ)*t))*w j)
      ((K 0).re-(K (t:UnitAddCircle)).re) := by
  have hAt (u : UnitAddCircle) : HasSum (fun j : ℤ ↦ w j*(fourier j u).re) (K u).re := by
    have h := Complex.reCLM.hasSum ((ContinuousMap.evalCLM ℂ u).hasSum hSeries)
    simpa only [ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,smul_eq_mul,Complex.reCLM_apply,
      Complex.re_ofReal_mul] using h
  have hZero : HasSum w (K 0).re := by simpa only [fourier_eval_zero,Complex.one_re,mul_one] using hAt 0
  have hSub := hZero.sub (hAt (t:UnitAddCircle))
  have he (j : ℤ) : w j - w j*(fourier j (t:UnitAddCircle)).re =
      (1-Real.cos (2*Real.pi*(j:ℝ)*t))*w j := by
    rw [re_fourier_unitAddCircle_coe]
    ring
  simpa only [he] using hSub

theorem tendsto_one_sub_cos_scaled_div_zero
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hPos : ∀ n, 0 < t n) (c : ℝ) :
    Tendsto (fun n ↦ (1-Real.cos (c*t n))/t n) atTop (𝓝 0) := by
  by_cases hc : c = 0
  · simp only [hc,zero_mul,Real.cos_zero,sub_self,zero_div]
    exact tendsto_const_nhds
  have hX : Tendsto (fun n ↦ c*t n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul c
  have hX' : Tendsto (fun n ↦ c*t n) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hX,Eventually.of_forall fun n ↦ mul_ne_zero hc (hPos n).ne'⟩
  have h := (Real.tendsto_one_sub_cos_div_nhdsNE_zero.comp hX').const_mul c
  rw [mul_zero] at h
  refine h.congr fun n ↦ ?_
  change c*((1-Real.cos (c*t n))/(c*t n)) = (1-Real.cos (c*t n))/t n
  field_simp [hc,(hPos n).ne']

theorem tendsto_covarianceDrop_div_zero_of_summable_frequency_energy
    {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j) (hW : Summable (fun j : ℤ ↦ |(j:ℝ)| *w j))
    {K : C(UnitAddCircle, ℂ)} (hSeries : HasSum (fun j : ℤ ↦ (w j:ℂ) • fourier j) K)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hPos : ∀ n, 0 < t n) :
    Tendsto (fun n ↦ ((K 0).re-(K (t n:UnitAddCircle)).re)/t n) atTop (𝓝 0) := by
  let F (n : ℕ) (j : ℤ) := ((1-Real.cos (2*Real.pi*(j:ℝ)*t n))/t n)*w j
  have hF (j : ℤ) : Tendsto (fun n ↦ F n j) atTop (𝓝 0) := by
    simpa only [F,zero_mul] using (tendsto_one_sub_cos_scaled_div_zero ht hPos (2*Real.pi*(j:ℝ))).mul_const (w j)
  have hBound (n : ℕ) (j : ℤ) : ‖F n j‖ ≤ (2*Real.pi)*(|(j:ℝ)| *w j) := by
    let x := 2*Real.pi*(j:ℝ)*t n
    have h₀ : 0 ≤ 1-Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
    have h₁ : 1-Real.cos x ≤ |x| := by
      have h := Real.abs_cos_sub_cos_le x 0
      rw [Real.cos_zero,sub_zero,abs_sub_comm,abs_of_nonneg h₀] at h
      exact h
    have hx : |x| = 2*Real.pi*|(j:ℝ)| *t n := by
      unfold x
      simp only [abs_mul,abs_of_nonneg (le_of_lt (hPos n)),abs_of_nonneg Real.pi_pos.le,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    change ‖((1-Real.cos x)/t n)*w j‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg h₀ (hPos n).le) (hw j))]
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₁ (hPos n).le) (hw j)).trans_eq
    rw [hx,mul_div_cancel_right₀ _ (hPos n).ne']
    ring
  have h := tendsto_tsum_of_dominated_convergence (hW.mul_left (2*Real.pi)) hF
    (Eventually.of_forall hBound)
  simp only [tsum_zero] at h
  refine h.congr fun n ↦ ?_
  have hSub := hasSum_fourier_covarianceDrop_cos hSeries (t n)
  have hScaled := hSub.mul_left (t n)⁻¹
  have he' : (fun j : ℤ ↦ (t n)⁻¹*((1-Real.cos (2*Real.pi*(j:ℝ)*t n))*w j)) = F n := by
    funext j
    unfold F
    rw [div_eq_mul_inv]
    ring
  rw [he'] at hScaled
  rw [hScaled.tsum_eq,div_eq_mul_inv,mul_comm]

theorem not_summable_circleMassFourierFrequencyEnergy_of_logVariation
    (R : ProbabilityMeasure C(unitInterval, ℝ)) {a : ℝ} (ha : 0 < a)
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪ ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(unitInterval, ℝ)))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hStat : ∀ u : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate u) = R.map ringPeriodicPath) :
    ¬ Summable (fun j : ℤ ↦ |(j:ℝ)| * ∫ f, ‖circleMassFourierCoordinate j f‖^2
      ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))) := by
  intro hSum
  let S := R.map ringPeriodicPath
  let K := circleMassCovariancePath (S : Measure C(UnitAddCircle, ℝ))
  let t (m : ℕ) := ((2:ℝ)^m)⁻¹
  have hT : Tendsto t atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
  have hSeries := hasSum_circleMassCovariancePath_fourierSeries S
    (integrable_norm_pow_map_ringPeriodicPath R 2 hN) hStat
  have h := tendsto_covarianceDrop_div_zero_of_summable_frequency_energy
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hSum hSeries hT (fun _ ↦ by dsimp [t]; positivity)
  have hV : Tendsto (fun m ↦ ∫ f, unitDyadicQuadraticVariation m f ∂(R : Measure C(unitInterval, ℝ)))
      atTop (𝓝 0) := by
    have hh := h.const_mul 2
    rw [mul_zero] at hh
    refine hh.congr fun m ↦ ?_
    rw [integral_unitDyadicQuadraticVariation_eq_covarianceDifference R hN hLoop hStat]
    change 2*(((K 0).re-(K (t m:UnitAddCircle)).re)/t m) =
      2*(2:ℝ)^m*((K 0).re-(K (t m:UnitAddCircle)).re)
    rw [div_eq_mul_inv,show (t m)⁻¹ = (2:ℝ)^m by simp [t]]
    ring
  obtain ⟨c,hc,hBound⟩ := exists_pos_eventually_integral_unitDyadicQuadraticVariation_lower R ha hAC hN
  exact (not_le_of_gt hc) (ge_of_tendsto hV hBound)

theorem not_summable_ringWindowMassFourierFrequencyEnergy_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hComp : ∀ V : Set C(unitInterval, ℝ), MeasurableSet V →
      (R : Measure C(unitInterval, ℝ)).real V ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real V)) :
    ¬ Summable (fun j : ℤ ↦ |(j:ℝ)| * ∫ f, ‖circleMassFourierCoordinate j f‖^2
      ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))) :=
  not_summable_circleMassFourierFrequencyEnergy_of_logVariation R ha
    (absolutelyContinuous_of_measureReal_le_sqrt hComp)
    (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 2).1
    (ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak)
    (ringWindowScaledMassProbability_weakLimit_circleLaw_translate m k hk hK left U hU hBulk hCount hWeak)

end NHBandPoisson
