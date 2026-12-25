module

public import NHBandPoisson.ReciprocalGaussianGammaFactorTaylor
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailFirstCorrection

/-! The lower tail divided by its leading exponential admits
an asymptotic expansion to every fixed order. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

private theorem tendsto_smallTailSeries_higher_terms_div_pow (n : ℕ) :
    let b := poissonSwitchBridgeEnergySmallTailSeriesParameter 0
    let β := b^2
    let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
    Tendsto (fun x : ℝ ↦
      (Real.exp (β/x)*(poissonSwitchBridgeEnergySmallTailSeries x).toReal-
        K*reciprocalGaussianGammaFactor b x)/x^n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  intro b β K
  have hβ : 0 < β := sq_pos_of_pos (poissonSwitchBridgeEnergySmallTailSeriesParameter_pos 0)
  obtain ⟨M,_,hM⟩ := exists_smallTailSeries_remainder_exponential_bound
  have hX : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin,
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with x hx h1
    exact ⟨hx,h1.le⟩
  have hFast : Tendsto (fun x : ℝ ↦ M*Real.exp (-4*β/x)/x^n) (𝓝[>] 0) (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (4*β) (by positivity)).comp
      (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop)).const_mul M
    rw [mul_zero] at h
    refine h.congr fun x ↦ ?_
    change M*((x⁻¹)^(n:ℝ)*Real.exp (-(4*β)*x⁻¹)) = _
    rw [Real.rpow_natCast,inv_pow,show -(4*β)*x⁻¹ = -4*β/x by rw [div_eq_mul_inv]; ring]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hFast ?_ ?_
  · filter_upwards [hX] with x hx
    exact div_nonneg (hM x hx).1 (pow_nonneg hx.1.le _)
  · filter_upwards [hX] with x hx
    exact div_le_div_of_nonneg_right (hM x hx).2 (pow_nonneg hx.1.le _)

theorem tendsto_poissonSwitchBridgeEnergySmallTailSeries_taylor_remainder (n : ℕ) :
    let β := (poissonSwitchBridgeEnergySmallTailSeriesParameter 0)^2
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    Tendsto (fun x : ℝ ↦
      (Real.exp (β/x)*(poissonSwitchBridgeEnergySmallTailSeries x).toReal-
        C*(∑ j ∈ Finset.range n, reciprocalGaussianGammaTaylorCoefficient β j*x^j))/x^n)
      (𝓝[>] (0:ℝ)) (𝓝 (C*reciprocalGaussianGammaTaylorCoefficient β n)) := by
  intro β C
  let b := poissonSwitchBridgeEnergySmallTailSeriesParameter 0
  let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
  let G := reciprocalGaussianGammaFactor b
  let a := reciprocalGaussianGammaTaylorCoefficient β
  have hb : 0 < b := poissonSwitchBridgeEnergySmallTailSeriesParameter_pos 0
  have hC : K*G 0 = C := by
    unfold G
    rw [reciprocalGaussianGammaFactor_zero hb]
    exact poissonSwitchBridgeEnergySeriesPrefactor
  have hG := (tendsto_reciprocalGaussianGammaFactor_taylor_remainder hb n).const_mul K
  change Tendsto (fun x : ℝ ↦ K*((G x-G 0*(∑ j ∈ Finset.range n, a j*x^j))/x^n))
    (𝓝[>] 0) (𝓝 (K*(G 0*a n))) at hG
  rw [← mul_assoc,hC] at hG
  have h := (tendsto_smallTailSeries_higher_terms_div_pow n).add hG
  rw [zero_add] at h
  refine h.congr fun x ↦ ?_
  change (Real.exp (β/x)*(poissonSwitchBridgeEnergySmallTailSeries x).toReal-K*G x)/x^n+
    K*((G x-G 0*(∑ j ∈ Finset.range n, a j*x^j))/x^n) = _
  rw [← hC]
  ring

theorem tendsto_poissonSwitchBridgeEnergyRawLaw_Iic_taylor_remainder (n : ℕ) :
    let β := poissonSwitchVarianceRate/8
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    Tendsto (fun x : ℝ ↦
      (Real.exp (β/x)*(poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x)-
        C*(∑ j ∈ Finset.range n, reciprocalGaussianGammaTaylorCoefficient β j*x^j))/x^n)
      (𝓝[>] (0:ℝ)) (𝓝 (C*reciprocalGaussianGammaTaylorCoefficient β n)) := by
  intro β C
  let P (x : ℝ) := C*(∑ j ∈ Finset.range n, reciprocalGaussianGammaTaylorCoefficient β j*x^j)
  let F (x : ℝ) := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x)
  let G (x : ℝ) := (poissonSwitchBridgeEnergySmallTailSeries x).toReal
  let f (x : ℝ) := (Real.exp (β/x)*F x-P x)/x^n
  let g (x : ℝ) := (Real.exp (β/x)*G x-P x)/x^n
  have hF : Continuous F := continuous_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic
  have hP : Continuous P := by unfold P; fun_prop
  have hD : ContinuousOn (fun x : ℝ ↦ β/x) (Ioi 0) :=
    continuousOn_const.div continuous_id.continuousOn fun x hx ↦ (show 0 < x from hx).ne'
  have hf : ContinuousOn f (Ioi 0) := by
    exact (((Real.continuous_exp.comp_continuousOn hD).mul hF.continuousOn).sub hP.continuousOn).div
      (continuous_id.pow n).continuousOn (fun x hx ↦ pow_ne_zero _ (show 0 < x from hx).ne')
  have he : f =ᵐ[volume] g := ae_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic_eq_smallTailSeries.mono
    fun x hx ↦ congrArg (fun y : ℝ ↦ (Real.exp (β/x)*y-P x)/x^n) hx
  have h := tendsto_poissonSwitchBridgeEnergySmallTailSeries_taylor_remainder n
  dsimp only at h
  rw [poissonSwitchBridgeEnergySmallTailSeriesParameter_zero_sq] at h
  exact tendsto_nhdsGT_of_ae_eq_of_continuousOn hf he h

theorem tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_taylor_remainder (n : ℕ) :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    Tendsto (fun x : ℝ ↦
      (Real.exp (β/x)*(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)-
        C*(∑ j ∈ Finset.range n, reciprocalGaussianGammaTaylorCoefficient β j*x^j))/x^n)
      (𝓝[>] (0:ℝ)) (𝓝 (C*reciprocalGaussianGammaTaylorCoefficient β n)) := by
  intro β C
  let scale := 4/Real.pi
  let β₀ := poissonSwitchVarianceRate/8
  have hs : 0 < scale := by unfold scale; positivity
  have hβ₀ : 0 < β₀ := by unfold β₀; positivity [poissonSwitchVarianceRate_pos]
  have hβ : β = β₀/scale := by unfold β β₀ scale; rw [div_div]
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hAt : Tendsto (fun x : ℝ ↦ scale*x) (𝓝[>] 0) (𝓝[>] 0) := by
    have h := (continuous_id.const_mul scale).continuousAt (x:=(0:ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rw [id_eq,mul_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h (hPos.mono fun _ hx ↦ mul_pos hs hx)
  have h := ((tendsto_poissonSwitchBridgeEnergyRawLaw_Iic_taylor_remainder n).comp hAt).const_mul (scale^n)
  let F (x : ℝ) := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x)
  let a := reciprocalGaussianGammaTaylorCoefficient
  change Tendsto (fun x : ℝ ↦ scale^n*((Real.exp (β₀/(scale*x))*F (scale*x)-
    C*(∑ j ∈ Finset.range n, a β₀ j*(scale*x)^j))/(scale*x)^n))
    (𝓝[>] 0) (𝓝 (scale^n*(C*a β₀ n))) at h
  have hA (j : ℕ) : a β j = scale^j*a β₀ j := by
    rw [hβ]
    exact reciprocalGaussianGammaTaylorCoefficient_div hβ₀ hs j
  rw [show scale^n*(C*a β₀ n) = C*a β n by rw [hA]; ring] at h
  refine h.congr' ?_
  filter_upwards [hPos] with x hx
  have hP : (∑ j ∈ Finset.range n, a β₀ j*(scale*x)^j) =
      ∑ j ∈ Finset.range n, a β j*x^j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j,mul_pow]
    ring
  have hE : β₀/(scale*x) = β/x := by rw [hβ]; exact (div_div β₀ scale x).symm
  rw [hP,hE,measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_eq_raw,
    show x/(4/Real.pi)⁻¹ = scale*x by unfold scale; rw [div_inv_eq_mul,mul_comm],mul_pow]
  change scale^n*((Real.exp (β/x)*F (scale*x)-C*(∑ j ∈ Finset.range n, a β j*x^j))/(scale^n*x^n)) =
    (Real.exp (β/x)*F (scale*x)-C*(∑ j ∈ Finset.range n, a β j*x^j))/x^n
  field_simp [hs.ne',hx.ne']

end NHBandPoisson.PlanarPoissonSample
