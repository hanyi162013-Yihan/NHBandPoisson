module

public import NHBandPoisson.CriticalRingFourierHalfOrderDivergence
public import NHBandPoisson.CriticalRingMassIncrementBound
public import Mathlib.Data.Nat.Log

/-! Mean square increments bounded linearly in time give
summable expected Fourier energies below half a derivative. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

private theorem cos_fourier_frequency_nonpos_in_dyadic_band {j : ℤ} {r : ℝ}
    (hr : 0 < r) (h₁ : r ≤ |(j:ℝ)|) (h₂ : |(j:ℝ)| ≤ 2*r) :
    Real.cos (2*Real.pi*(j:ℝ)*(4*r)⁻¹) ≤ 0 := by
  let x := 2*Real.pi*(j:ℝ)*(4*r)⁻¹
  have hx : |x| = 2*Real.pi*|(j:ℝ)| /(4*r) := by
    rw [show x = 2*Real.pi*(j:ℝ)/(4*r) by simp [x,div_eq_mul_inv],
      abs_div,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_pos Real.pi_pos,abs_of_pos (by positivity : 0 < 4*r)]
  have hLower : Real.pi/2 ≤ |x| := by
    rw [hx,le_div_iff₀ (by positivity : 0 < 4*r)]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le]
  have hUpper : |x| ≤ Real.pi+Real.pi/2 := by
    rw [hx,div_le_iff₀ (by positivity : 0 < 4*r)]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le,mul_pos Real.pi_pos hr]
  have h := Real.cos_nonpos_of_pi_div_two_le_of_le hLower hUpper
  rcases le_total 0 x with hx₀ | hx₀
  · rwa [abs_of_nonneg hx₀] at h
  · rwa [abs_of_nonpos hx₀,Real.cos_neg] at h

theorem summable_frequency_rpow_of_linear_covarianceDrop
    {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j)
    {K : C(UnitAddCircle, ℂ)} (hSeries : HasSum (fun j : ℤ ↦ (w j:ℂ) • fourier j) K)
    {B : ℝ} (hB : 0 ≤ B)
    (hDrop : ∀ t ∈ Icc (0:ℝ) 1, (K 0).re-(K (t:UnitAddCircle)).re ≤ B*t)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    Summable (fun j : ℤ ↦ |(j:ℝ)| ^ p*w j) := by
  let F (j : ℤ) := |(j:ℝ)| ^ p*w j
  let H (m : ℕ) := (B*(2:ℝ)^p/4)*(((2:ℝ)^p/2)^m)
  have hH₀ (m : ℕ) : 0 ≤ H m := by dsimp [H]; positivity
  have hRatio : (2:ℝ)^p/2 < 1 := by
    apply (div_lt_one (by norm_num : 0 < (2:ℝ))).mpr
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1 < (2:ℝ)) hp'
  have hH : Summable H :=
    (summable_geometric_of_lt_one (by positivity) hRatio).mul_left _
  let mOf (j : ℤ) := Nat.log 2 j.natAbs
  have hAbs (j : ℤ) : |(j:ℝ)| = (j.natAbs:ℝ) := by
    rw [← Int.cast_abs]
    simpa only [Int.cast_natCast] using (congrArg (fun z : ℤ ↦ (z:ℝ)) (Int.natCast_natAbs j)).symm
  have hShell (m : ℕ) (s : Finset ℤ) (hs : ∀ j ∈ s, j ≠ 0 ∧ mOf j = m) :
      (∑ j ∈ s, F j) ≤ H m := by
    let r := (2:ℝ)^m
    let t := (4*r)⁻¹
    have hr : 0 < r := by dsimp [r]; positivity
    have hr₁ : 1 ≤ r := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨inv_nonneg.mpr (by positivity),
      inv_le_one_of_one_le₀ (by linarith only [hr₁])⟩
    have hj (j : ℤ) (hjs : j ∈ s) : r ≤ |(j:ℝ)| ∧ |(j:ℝ)| ≤ 2*r := by
      obtain ⟨hj,hm⟩ := hs j hjs
      have hn : j.natAbs ≠ 0 := mt Int.natAbs_eq_zero.mp hj
      have hv := Nat.pow_log_le_self 2 hn
      have hv' := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j.natAbs).le
      change Nat.log 2 j.natAbs = m at hm
      rw [hm] at hv hv'
      rw [hAbs]
      refine ⟨by dsimp [r]; exact_mod_cast hv,?_⟩
      rw [show 2*r = (2:ℝ)^(m+1) by dsimp [r]; rw [pow_succ,mul_comm]]
      exact_mod_cast hv'
    have hCos := hasSum_fourier_covarianceDrop_cos hSeries t
    have hS₀ (j : ℤ) : 0 ≤ (1-Real.cos (2*Real.pi*(j:ℝ)*t))*w j :=
      mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hw j)
    have hMass : (∑ j ∈ s, w j) ≤ B*t := by
      calc
        _ ≤ ∑ j ∈ s, (1-Real.cos (2*Real.pi*(j:ℝ)*t))*w j := by
          apply Finset.sum_le_sum
          intro j hjs
          have hcos := cos_fourier_frequency_nonpos_in_dyadic_band hr (hj j hjs).1 (hj j hjs).2
          exact le_mul_of_one_le_left (hw j) (by dsimp [t]; linarith only [hcos])
        _ ≤ _ := (hCos.summable.sum_le_tsum s (fun j _ ↦ hS₀ j)).trans
          (hCos.tsum_eq.symm ▸ hDrop t ht)
    calc
      _ ≤ (2*r)^p*(∑ j ∈ s, w j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hjs
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hj j hjs).2 hp.le) (hw j)
      _ ≤ (2*r)^p*(B*t) := mul_le_mul_of_nonneg_left hMass (Real.rpow_nonneg (by positivity) _)
      _ = H m := by
        unfold H t r
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
          mul_comm (m:ℝ),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,div_pow]
        field_simp
  apply summable_of_sum_le (c := ∑' m, H m) (fun j ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw j))
  intro s
  let s₀ := s.erase 0
  have h0 : F 0 = 0 := by simp [F,Real.zero_rpow hp.ne']
  have he : (∑ j ∈ s, F j) = ∑ j ∈ s₀, F j := by
    by_cases h : (0:ℤ) ∈ s
    · rw [← Finset.sum_erase_add _ F h,h0,add_zero]
    · simp [s₀,h]
  rw [he,← Finset.sum_fiberwise_of_maps_to (fun j hj ↦ Finset.mem_image_of_mem mOf hj) F]
  refine (Finset.sum_le_sum (fun m _ ↦ hShell m _ ?_)).trans
    (hH.sum_le_tsum (s₀.image mOf) (fun m _ ↦ hH₀ m))
  intro j hj
  have h := Finset.mem_filter.mp hj
  exact ⟨(Finset.mem_erase.mp h.1).1,h.2⟩

theorem summable_circleMassFourierFrequencyRpow_of_reference_comparison
    (R : ProbabilityMeasure C(unitInterval, ℝ)) {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hStat : ∀ u : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate u) = R.map ringPeriodicPath)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    Summable (fun j : ℤ ↦ |(j:ℝ)| ^ p * ∫ f, ‖circleMassFourierCoordinate j f‖^2
      ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))) := by
  let S := R.map ringPeriodicPath
  let K := circleMassCovariancePath (S : Measure C(UnitAddCircle, ℝ))
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 2).1
  have hNS := integrable_norm_pow_map_ringPeriodicPath R 2 hN
  obtain ⟨M,hM,hInc⟩ := exists_uniform_integral_massIncrementSq_le_dist_of_reference_comparison ha hC R hComp
  apply summable_frequency_rpow_of_linear_covarianceDrop
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (hasSum_circleMassCovariancePath_fourierSeries S hNS hStat) (show 0 ≤ M/2 by positivity) _ hp hp'
  intro x hx
  let t : unitInterval := ⟨x,hx⟩
  let u : UnitAddCircle := (x:UnitAddCircle)
  let G (f : C(UnitAddCircle, ℝ)) := (f u-f 0)^2
  have hG : Continuous G := ((continuous_eval_const u).sub (continuous_eval_const (0:UnitAddCircle))).fun_pow 2
  have hI : (∫ f, G f ∂(S : Measure C(UnitAddCircle, ℝ))) =
      ∫ f, (f t-f 0)^2 ∂(R : Measure C(unitInterval, ℝ)) := by
    unfold S
    rw [ProbabilityMeasure.toMeasure_map,integral_map continuous_ringPeriodicPath.measurable.aemeasurable
      hG.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hLoop] with f hf
    change (ringPeriodicPath f ((t:ℝ):UnitAddCircle)-ringPeriodicPath f 0)^2 = _
    rw [ringPeriodicPath_apply_coe_of_loop f hf t]
    have he := ringPeriodicPath_apply_coe_of_loop f hf (0:unitInterval)
    rw [show (((0:unitInterval):ℝ):UnitAddCircle) = 0 from AddCircle.coe_zero (1:ℝ)] at he
    rw [he]
  have hCov := integral_circleMassIncrementSq_eq_covarianceDifference S hNS hStat u
  change (∫ f, G f ∂(S : Measure C(UnitAddCircle, ℝ))) = 2*((K 0).re-(K u).re) at hCov
  rw [hI] at hCov
  have he : dist t (0:unitInterval) = x := by
    change dist x (0:ℝ) = x
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
  have h := hInc t 0
  rw [he,hCov] at h
  change (K 0).re-(K u).re ≤ M/2*x
  linarith only [h]

theorem ae_summable_circleMassFourierFrequencyRpow_of_expected_summable
    (S : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (S : Measure C(UnitAddCircle, ℝ)))
    {p : ℝ}
    (hS : Summable (fun j : ℤ ↦ |(j:ℝ)| ^ p * ∫ f, ‖circleMassFourierCoordinate j f‖^2
      ∂(S : Measure C(UnitAddCircle, ℝ)))) :
    ∀ᵐ f ∂(S : Measure C(UnitAddCircle, ℝ)),
      Summable (fun j : ℤ ↦ |(j:ℝ)| ^ p * ‖circleMassFourierCoordinate j f‖^2) := by
  let μ := (S : Measure C(UnitAddCircle, ℝ))
  let F (j : ℤ) (f : C(UnitAddCircle, ℝ)) := |(j:ℝ)| ^ p * ‖circleMassFourierCoordinate j f‖^2
  have hF₀ (j : ℤ) (f : C(UnitAddCircle, ℝ)) : 0 ≤ F j f :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hF (j : ℤ) : Measurable (F j) :=
    ((continuous_circleMassFourierCoordinate j).norm.fun_pow 2).measurable.const_mul _
  have hI (j : ℤ) : Integrable (fun f : C(UnitAddCircle, ℝ) ↦ ‖circleMassFourierCoordinate j f‖^2) μ := by
    refine ((hN.add (integrable_const 1)).const_mul 2).mono'
      ((continuous_circleMassFourierCoordinate j).norm.fun_pow 2).aestronglyMeasurable ?_
    apply ae_of_all
    intro f
    change ‖‖circleMassFourierCoordinate j f‖^2‖ ≤ 2*(‖f‖^2+1)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_circleMassFourierCoordinate_le j f) 2).trans
      (by nlinarith [sq_nonneg (‖f‖-1)])
  have hInt : (∫⁻ f, ∑' j : ℤ, ENNReal.ofReal (F j f) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun j ↦ (hF j).ennreal_ofReal.aemeasurable)]
    have he (j : ℤ) : (∫⁻ f, ENNReal.ofReal (F j f) ∂μ) =
        ENNReal.ofReal (|(j:ℝ)| ^ p * ∫ f, ‖circleMassFourierCoordinate j f‖^2 ∂μ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((hI j).const_mul _) (ae_of_all _ (hF₀ j))]
      exact congrArg ENNReal.ofReal (integral_const_mul _ _)
    simp_rw [he]
    exact hS.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun j ↦ (hF j).ennreal_ofReal) hInt] with f hf
  have h := ENNReal.tsum_coe_ne_top_iff_summable.mp hf.ne
  have h' := NNReal.summable_coe.mpr h
  change Summable (fun j : ℤ ↦ ((F j f).toNNReal:ℝ)) at h'
  have he : (fun j : ℤ ↦ ((F j f).toNNReal:ℝ)) = fun j ↦ F j f :=
    funext fun j ↦ Real.coe_toNNReal _ (hF₀ j f)
  rwa [he] at h'

theorem summable_and_ae_summable_ringWindowMassFourierFrequencyRpow_of_weakLimit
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
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real V))
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let S := (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
    Summable (fun j : ℤ ↦ |(j:ℝ)| ^ p * ∫ f, ‖circleMassFourierCoordinate j f‖^2 ∂S) ∧
      (∀ᵐ f ∂S, Summable (fun j : ℤ ↦ |(j:ℝ)| ^ p * ‖circleMassFourierCoordinate j f‖^2)) := by
  have h := summable_circleMassFourierFrequencyRpow_of_reference_comparison R ha hC hComp
    (ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak)
    (ringWindowScaledMassProbability_weakLimit_circleLaw_translate m k hk hK left U hU hBulk hCount hWeak) hp hp'
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 2).1
  exact ⟨h,ae_summable_circleMassFourierFrequencyRpow_of_expected_summable (R.map ringPeriodicPath)
    (integrable_norm_pow_map_ringPeriodicPath R 2 hN) h⟩

end NHBandPoisson
