module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaMoments
public import NHBandPoisson.CenteredExponentialFifthMoment

/-! Both centered remainders have uniformly bounded exponential moments
at arguments up to the inverse of four times the omitted standard deviation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonSwitchBridgeSineVariance_le_sqrt_omittedVariance (N k : ℕ) :
    poissonSwitchBridgeSineVariance (N+k) ≤ Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance N) := by
  let v := poissonSwitchBridgeSineVariance (N+k)
  let S := poissonSwitchBridgeSineVariancePowerTail 2 N
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  have hs := (summable_poissonSwitchBridgeSineVariance_pow_tail (q:=2) (by decide) N).sum_le_tsum
    {k} (fun i _ ↦ sq_nonneg (poissonSwitchBridgeSineVariance (N+i)))
  rw [Finset.sum_singleton] at hs
  change v^2 ≤ S at hs
  have hV : V = 2*S := poissonSwitchBridgeEnergyOmittedVariance_eq_twice_second_powerTail N
  rw [← Real.sqrt_sq (poissonSwitchBridgeSineVariance_pos (N+k)).le]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])

private theorem sq_argument_mul_omittedVariance_le {N : ℕ} {a : ℝ}
    (ha : |a| *Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance N) ≤ 1/4) :
    a^2*poissonSwitchBridgeEnergyOmittedVariance N ≤ 1/16 := by
  have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) ha 2
  rw [mul_pow,sq_abs,Real.sq_sqrt (poissonSwitchBridgeEnergyOmittedVariance_nonneg N)] at h
  exact h.trans_eq (by norm_num)

set_option maxHeartbeats 2000000 in
theorem lintegral_exp_centered_poissonSwitchBridgeEnergyRemainder_le (N : ℕ) {a : ℝ}
    (ha : |a| *Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance N) ≤ 1/4) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let D (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum N f-
      poissonSwitchBridgeEnergyOmittedMean N
    (∫⁻ f, ENNReal.ofReal (Real.exp (a*D f)) ∂μ) ≤ ENNReal.ofReal (Real.exp 1) := by
  intro μ D
  let v (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  let B := poissonSwitchBridgeCenteredEnergyBlock N
  let q (k : ℕ) := 1-2*a*v k
  have hv (k : ℕ) : 0 ≤ v k := (poissonSwitchBridgeSineVariance_pos _).le
  have hSmall (k : ℕ) : |2*a*v k| ≤ 1/2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (hv k),abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have t := mul_le_mul_of_nonneg_left (poissonSwitchBridgeSineVariance_le_sqrt_omittedVariance N k) (abs_nonneg a)
    change |a| *v k ≤ |a| *Real.sqrt V at t
    linarith [t.trans ha]
  have hq (k : ℕ) : 0 < q k := by
    unfold q
    linarith [(le_abs_self (2*a*v k)).trans (hSmall k)]
  have hFinite (M : ℕ) :
      (∫⁻ f, ENNReal.ofReal (Real.exp (a*B M f)) ∂μ) ≤ ENNReal.ofReal (Real.exp 1) := by
    let b := ∑ k ∈ Finset.range M, v k
    let H (f : C(unitInterval, ℝ)) := ∑ k ∈ Finset.range M, (unitIntervalSineCoordinate (k+N) f)^2
    let P := ∏ k ∈ Finset.range M, q k
    have hH : Measurable H :=
      Finset.measurable_fun_sum _ fun k _ ↦ ((unitIntervalSineCoordinate (k+N)).continuous.measurable).pow_const _
    have he (f : C(unitInterval, ℝ)) : B M f = H f-b := by
      unfold B H b v poissonSwitchBridgeCenteredEnergyBlock poissonSwitchBridgeCenteredSineSquare
      rw [Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm]
    have hP : 0 < P := Finset.prod_pos fun k _ ↦ hq k
    have hI : (∫⁻ f, ENNReal.ofReal (Real.exp (a*H f)) ∂μ) =
        ENNReal.ofReal (Real.sqrt P)⁻¹ := by
      unfold H P q v
      have h := lintegral_exp_mul_poissonSwitchBridgeSineBlock N M
        (a := a) (fun k ↦ by simpa only [Nat.add_comm k N] using hq k)
      convert h using 4
      apply Finset.prod_congr rfl
      intro k _
      rw [Nat.add_comm N k]
    have hExp (f : C(unitInterval, ℝ)) : Real.exp (a*B M f) =
        Real.exp (-a*b)*Real.exp (a*H f) := by
      rw [he,← Real.exp_add]
      congr 1
      ring
    simp_rw [hExp,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have hG : Measurable (fun f ↦ ENNReal.ofReal (Real.exp (a*H f))) :=
      (Real.continuous_exp.measurable.comp (hH.const_mul a)).ennreal_ofReal
    rw [lintegral_const_mul _ hG,hI,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) (inv_pos.mpr (Real.sqrt_pos.mpr hP))) (Real.exp_pos _)).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero (Real.sqrt_pos.mpr hP).ne'),
      Real.log_exp,Real.log_exp,Real.log_inv,Real.log_sqrt hP.le]
    have hh (k : ℕ) : -a*v k-Real.log (q k)/2 ≤ 4*a^2*(v k)^2 := by
      have h := abs_log_one_sub_add_le_two_sq (hSmall k)
      have h' := (neg_le_abs (Real.log (q k)+2*a*v k)).trans h
      nlinarith
    have hSum : (∑ k ∈ Finset.range M, (v k)^2) ≤ V/2 := by
      have h := (summable_poissonSwitchBridgeSineVariance_pow_tail (q:=2) (by decide) N).sum_le_tsum
        (Finset.range M) (fun k _ ↦ sq_nonneg (v k))
      change (∑ k ∈ Finset.range M, (v k)^2) ≤ poissonSwitchBridgeSineVariancePowerTail 2 N at h
      have hv' := poissonSwitchBridgeEnergyOmittedVariance_eq_twice_second_powerTail N
      linarith
    change -a*b-Real.log P/2 ≤ 1
    unfold P b
    rw [Real.log_prod (fun k _ ↦ (hq k).ne')]
    calc
      _ = ∑ k ∈ Finset.range M, (-a*v k-Real.log (q k)/2) := by
        rw [Finset.sum_sub_distrib,Finset.sum_div,← Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range M, 4*a^2*(v k)^2 := Finset.sum_le_sum fun k _ ↦ hh k
      _ = (4*a^2)*∑ k ∈ Finset.range M, (v k)^2 := by rw [Finset.mul_sum]
      _ ≤ (4*a^2)*(V/2) := mul_le_mul_of_nonneg_left hSum (by positivity)
      _ ≤ 1 := by nlinarith [sq_argument_mul_omittedVariance_le ha]
  let G (x : ℝ) := ENNReal.ofReal (Real.exp (a*x))
  have hG : Continuous G := ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.const_mul _))
  have hLim (f : C(unitInterval, ℝ)) :
      liminf (fun M ↦ G (B M f)) atTop = G (D f) :=
    ((hG.tendsto _).comp (tendsto_poissonSwitchBridgeCenteredEnergyBlock N f)).liminf_eq
  change (∫⁻ f, G (D f) ∂μ) ≤ _
  simp_rw [← hLim]
  exact (lintegral_liminf_le (fun M ↦ hG.measurable.comp (measurable_poissonSwitchBridgeCenteredEnergyBlock N M))).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hFinite))

set_option maxHeartbeats 2000000 in
theorem lintegral_exp_centered_shiftedGamma_remainder_le (N : ℕ) {a : ℝ}
    (ha : |a| *Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance N) ≤ 1/4) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a*(x-poissonSwitchBridgeEnergyOmittedMean N)))
      ∂(poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N:Measure ℝ)) ≤ ENNReal.ofReal (Real.exp 1) := by
  let α := poissonSwitchBridgeEnergyGammaShape N
  let θ := poissonSwitchBridgeEnergyGammaScale N
  let δ := poissonSwitchBridgeEnergyGammaShift N
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  have hθ : 0 < θ := poissonSwitchBridgeEnergyGammaScale_pos N
  have hα : 0 < α := poissonSwitchBridgeEnergyGammaShape_pos N
  obtain ⟨hm,hV,_,_⟩ := poissonSwitchBridgeEnergyGamma_parameters N
  change δ+α*θ = m at hm
  change α*θ^2 = V at hV
  have hθ' : θ ≤ 2*Real.sqrt V := (poissonSwitchBridgeEnergyGammaScale_le_two_sineVariance N).trans
    (mul_le_mul_of_nonneg_left (by simpa only [add_zero] using
      poissonSwitchBridgeSineVariance_le_sqrt_omittedVariance N 0) (by norm_num))
  have hSmall : |a*θ| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg hθ.le]
    have h := mul_le_mul_of_nonneg_left hθ' (abs_nonneg a)
    linarith
  have hq : 0 < 1-a*θ := by linarith [(le_abs_self (a*θ)).trans hSmall]
  have hr : 0 < θ⁻¹-a := by
    rw [← one_div]
    exact sub_pos.mpr ((lt_div_iff₀ hθ).mpr (by linarith))
  have hg : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (a*(x-m)))) := by fun_prop
  have hφ : Measurable (fun x : ℝ ↦ δ+x) := measurable_id.const_add _
  change (∫⁻ x, ENNReal.ofReal (Real.exp (a*(x-m))) ∂(gammaMeasure α θ⁻¹).map (fun x ↦ δ+x)) ≤ _
  rw [lintegral_map hg hφ]
  have he (x : ℝ) : Real.exp (a*(δ+x-m)) = Real.exp (-a*α*θ)*Real.exp (-(-a)*x) := by
    rw [← Real.exp_add,← hm]
    congr 1
    ring
  simp_rw [he,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul _ (by fun_prop),
    lintegral_exp_neg_mul_realShapeGamma hα (inv_pos.mpr hθ) (by simpa only [sub_eq_add_neg] using hr),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hR : θ⁻¹/(θ⁻¹+ -a) = (1-a*θ)⁻¹ := by
    field_simp [hθ.ne',hq.ne',show θ⁻¹+ -a ≠ 0 from hr.ne'] <;> simp only [sub_eq_add_neg]
  rw [hR,Real.rpow_def_of_pos (inv_pos.mpr hq),Real.log_inv,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h := (neg_le_abs (Real.log (1-a*θ)+a*θ)).trans (abs_log_one_sub_add_le_two_sq hSmall)
  have h' := mul_le_mul_of_nonneg_left h hα.le
  have hB := sq_argument_mul_omittedVariance_le ha
  change a^2*V ≤ 1/16 at hB
  rw [← hV] at hB
  nlinarith

theorem integrable_and_abs_fifth_poissonSwitchBridgeEnergy_remainders_le (N : ℕ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let R := (poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N : Measure ℝ)
    let D (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum N f-
      poissonSwitchBridgeEnergyOmittedMean N
    let E (x : ℝ) := x-poissonSwitchBridgeEnergyOmittedMean N
    let B := (240*Real.exp 1)*(4*Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance N))^5
    Integrable (fun f ↦ |D f|^5) μ ∧ (∫ f, |D f|^5 ∂μ) ≤ B ∧
    Integrable (fun x ↦ |E x|^5) R ∧ (∫ x, |E x|^5 ∂R) ≤ B := by
  intro μ R D E B
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  let s := 4*Real.sqrt V
  have hV : 0 < V := poissonSwitchBridgeEnergyOmittedVariance_pos N
  have hs : 0 < s := by unfold s; positivity
  have hArg : |s⁻¹| *Real.sqrt V ≤ 1/4 := by
    rw [abs_of_nonneg (inv_pos.mpr hs).le]
    unfold s
    field_simp [(Real.sqrt_pos.mpr hV).ne']
    <;> linarith
  have hArg' : |-s⁻¹| *Real.sqrt V ≤ 1/4 := by rw [abs_neg]; exact hArg
  have hD : Measurable D := (continuous_unitIntervalPathEnergy.measurable.sub
    (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable).sub_const _
  have hE : Measurable E := measurable_id.sub_const _
  have hB : 0 ≤ Real.exp 1 := Real.exp_nonneg _
  have hd := integrable_and_abs_fifth_le_of_exp_bounds hD hs hB
    (by simpa only [div_eq_mul_inv,mul_comm (s⁻¹)] using
      lintegral_exp_centered_poissonSwitchBridgeEnergyRemainder_le N hArg)
    (by simpa only [div_eq_mul_inv,neg_mul,mul_comm (s⁻¹)] using
      lintegral_exp_centered_poissonSwitchBridgeEnergyRemainder_le N hArg')
  have he := integrable_and_abs_fifth_le_of_exp_bounds hE hs hB
    (by simpa only [div_eq_mul_inv,mul_comm (s⁻¹)] using
      lintegral_exp_centered_shiftedGamma_remainder_le N hArg)
    (by simpa only [div_eq_mul_inv,neg_mul,mul_comm (s⁻¹)] using
      lintegral_exp_centered_shiftedGamma_remainder_le N hArg')
  exact ⟨hd.1,hd.2,he.1,he.2⟩

end NHBandPoisson.PlanarPoissonSample
