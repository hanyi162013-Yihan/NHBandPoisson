module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureOrderMonotonicity
public import NHBandPoisson.RealGaussianQuadratureDiscreteSupportBound
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! The discrete sine spectrum gives a product bound on the resolvent
bias and controls the deterministic shift by a shorter variance tail. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Polynomial Set
open scoped Interval Topology

namespace NHBandPoisson.PlanarPoissonSample

private theorem strictAnti_poissonSwitchBridgeTailSineVariance (N : ℕ) :
    StrictAnti (poissonSwitchBridgeTailSineVariance N) :=
  fun _ _ h ↦ strictAnti_poissonSwitchBridgeSineVariance (Nat.add_lt_add_left h N)

set_option maxHeartbeats 3600000 in
theorem poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_le_discrete_product
    (N : ℕ) {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 < b) :
    let x := poissonSwitchBridgeTailSineVariance N
    poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd b ≤
      (∑' k, (x (k+d))^2/(1+b*x (k+d)))*(∏ j ∈ Finset.range d, b*x j/(1+b*x j))^2 := by
  intro x
  let w (k : ℕ) := (x k)^2
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let z := -b⁻¹
  have hz : z ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr hb.le)
  have hPos (k : ℕ) : 0 < x k := (poissonSwitchBridgeTailSineVariance_interior N k).1
  have h := RealPositiveGaussianQuadrature.reciprocal_defect_le_discrete_support_product
    (poissonSwitchBridgeTailSineVariance_interior N) (strictAnti_poissonSwitchBridgeTailSineVariance N)
    (summable_poissonSwitchBridgeTailSineVariance_sq N) (fun k ↦ sq_pos_of_pos (hPos k))
    hd Q hz (summable_poissonSwitchBridgeTailSineVariance_sq_div_sub N hz)
  have hRatio (y v : ℝ) : v/(y-z) = b*(v/(1+b*y)) := by
    have hDen : y-z = (1+b*y)/b := by unfold z; field_simp [hb.ne']; ring
    rw [hDen,div_div_eq_mul_div]
    ring
  have hProd : (∏ j ∈ Finset.range d, x j/(x j-z)) = ∏ j ∈ Finset.range d, b*x j/(1+b*x j) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [hRatio,← mul_div_assoc]
  change ((∑' k, w k/(x k-z))-(∑ t ∈ Q.nodes, Q.weight t/(t-z))) ≤
    (∑' k, w (k+d)/(x (k+d)-z))*(∏ j ∈ Finset.range d, x j/(x j-z))^2 at h
  rw [hProd] at h
  simp_rw [hRatio,tsum_mul_left,← Finset.mul_sum,← mul_sub] at h
  rw [mul_assoc] at h
  exact le_of_not_gt fun hbad ↦ (not_le_of_gt (mul_lt_mul_of_pos_left hbad hb)) h

theorem poissonSwitchBridgeEnergyGammaQuadratureShift_le_omittedMean (N : ℕ) {d : ℕ} (hd : 0 < d) :
    poissonSwitchBridgeEnergyGammaQuadratureShift N hd ≤ poissonSwitchBridgeEnergyOmittedMean (N+d) := by
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let x := poissonSwitchBridgeTailSineVariance N
  let w (k : ℕ) := (x k)^2
  have hX (k : ℕ) : 0 < x k := (poissonSwitchBridgeTailSineVariance_interior N k).1
  have h := RealPositiveGaussianQuadrature.reciprocal_defect_le_discrete_support_product
    (poissonSwitchBridgeTailSineVariance_interior N) (strictAnti_poissonSwitchBridgeTailSineVariance N)
    (summable_poissonSwitchBridgeTailSineVariance_sq N) (fun k ↦ sq_pos_of_pos (hX k))
    hd Q (z:=(0:ℝ)) le_rfl (summable_poissonSwitchBridgeTailSineVariance_sq_div_sub N le_rfl)
  change ((∑' k, w k/(x k-0))-(∑ t ∈ Q.nodes, Q.weight t/(t-0))) ≤
    (∑' k, w (k+d)/(x (k+d)-0))*(∏ j ∈ Finset.range d, x j/(x j-0))^2 at h
  have hw (k : ℕ) : w k/x k = x k := by unfold w; rw [pow_two,mul_div_cancel_right₀ _ (hX k).ne']
  simp only [sub_zero,hw,fun k ↦ div_self (hX k).ne',Finset.prod_const_one,one_pow,mul_one] at h
  have he : (∑' k, x (k+d)) = poissonSwitchBridgeEnergyOmittedMean (N+d) := by
    rw [poissonSwitchBridgeEnergyOmittedMean_eq_tsum]
    apply tsum_congr
    intro k
    change poissonSwitchBridgeSineVariance (N+(k+d)) = poissonSwitchBridgeSineVariance (N+d+k)
    rw [Nat.add_comm k d,← Nat.add_assoc]
  rw [he] at h
  change poissonSwitchBridgeEnergyOmittedMean N-(∑ t ∈ Q.nodes, Q.weight t/t) ≤ _
  rw [poissonSwitchBridgeEnergyOmittedMean_eq_tsum]
  exact h

theorem tendsto_poissonSwitchBridgeEnergyGammaQuadratureShift_in_order (N : ℕ) :
    Tendsto (fun d : ℕ ↦ poissonSwitchBridgeEnergyGammaQuadratureShift N (Nat.succ_pos d)) atTop (𝓝 0) := by
  have hN : Tendsto (fun d : ℕ ↦ N+(d+1)) atTop atTop :=
    tendsto_atTop_mono (fun d ↦ by change d ≤ N+(d+1); omega) tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_poissonSwitchBridgeEnergyOmittedMean.comp hN)
  · exact fun d ↦ (poissonSwitchBridgeEnergyGammaQuadratureShift_pos N (Nat.succ_pos d)).le
  · exact fun d ↦ poissonSwitchBridgeEnergyGammaQuadratureShift_le_omittedMean N (Nat.succ_pos d)

set_option maxHeartbeats 4100000 in
theorem poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_le_factorial
    (N : ℕ) {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) :
    let a := poissonSwitchVarianceRate/Real.pi^2
    let S := poissonSwitchBridgeSineVariancePowerTail 2 (N+d)
    let H := (((N+1).ascFactorial d : ℕ) : ℝ)
    poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd b ≤ S*(b*a)^(2*d)/H^4 := by
  intro a S H
  rcases hb.eq_or_lt with rfl | hb'
  · rw [poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_eq N hd le_rfl]
    simp [zero_pow (show 2*d ≠ 0 by omega)]
  let x := poissonSwitchBridgeTailSineVariance N
  let f (k : ℕ) := (x (k+d))^2/(1+b*x (k+d))
  let q (j : ℕ) := b*x j/(1+b*x j)
  let B := ∏ j ∈ Finset.range d, q j
  have hx (j : ℕ) : 0 < x j := (poissonSwitchBridgeTailSineVariance_interior N j).1
  have hDen (j : ℕ) : 1 ≤ 1+b*x j := le_add_of_nonneg_right (mul_nonneg hb'.le (hx j).le)
  have ha : 0 < a := by unfold a; positivity [poissonSwitchVarianceRate_pos]
  have hB : 0 ≤ B := Finset.prod_nonneg fun j _ ↦ div_nonneg (mul_nonneg hb'.le (hx j).le)
    (zero_le_one.trans (hDen j))
  have hAsc : (∏ j ∈ Finset.range d, (((N+j:ℕ):ℝ)+1)) = H := by
    unfold H
    rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  have hBP : B ≤ (b*a)^d/H^2 := by
    calc
      _ ≤ ∏ j ∈ Finset.range d, b*x j := Finset.prod_le_prod₀
        (fun j _ ↦ div_nonneg (mul_nonneg hb'.le (hx j).le) (zero_le_one.trans (hDen j)))
        (fun j _ ↦ div_le_self (mul_nonneg hb'.le (hx j).le) (hDen j))
      _ = _ := by
        have he (j : ℕ) : b*x j = (b*a)/((((N+j:ℕ):ℝ)+1)^2) := by
          unfold x
          rw [poissonSwitchBridgeTailSineVariance,poissonSwitchBridgeSineVariance_eq_div_sq]
          ring
        simp_rw [he,Finset.prod_div_distrib,Finset.prod_const,Finset.card_range,Finset.prod_pow,hAsc]
  have hTop (k : ℕ) : f k ≤ (x (k+d))^2 := div_le_self (sq_nonneg _) (hDen (k+d))
  have hV : Summable (fun k ↦ (x (k+d))^2) :=
    (summable_poissonSwitchBridgeTailSineVariance_sq N).comp_injective
      (fun _ _ h ↦ Nat.add_right_cancel h)
  have hf : Summable f := hV.of_nonneg_of_le
    (fun k ↦ div_nonneg (sq_nonneg _) (zero_le_one.trans (hDen (k+d)))) hTop
  have hSum : (∑' k, f k) ≤ S := by
    refine (hf.tsum_le_tsum hTop hV).trans_eq ?_
    apply tsum_congr
    intro k
    change (poissonSwitchBridgeSineVariance (N+(k+d)))^2 =
      (poissonSwitchBridgeSineVariance (N+d+k))^2
    rw [Nat.add_comm k d,← Nat.add_assoc]
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ sq_nonneg _
  have hSq := pow_le_pow_left₀ hB hBP 2
  calc
    _ ≤ (∑' k, f k)*B^2 := poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_le_discrete_product N hd hb'
    _ ≤ S*((b*a)^d/H^2)^2 := mul_le_mul hSum hSq (sq_nonneg B) hS
    _ = _ := by
      rw [div_pow,← pow_mul (b*a) d 2,← pow_mul H 2 2,← mul_div_assoc,mul_comm d 2]

set_option maxHeartbeats 4000000 in
theorem poissonSwitchBridgeEnergyGammaQuadratureLogBias_le_factorial
    (N : ℕ) {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    let a := poissonSwitchVarianceRate/Real.pi^2
    let S := poissonSwitchBridgeSineVariancePowerTail 2 (N+d)
    let H := (((N+1).ascFactorial d : ℕ) : ℝ)
    Real.log (poissonSwitchBridgeEnergyLaplace u)-
      Real.log (poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd) ≤
        u^2*S*(2*u*a)^(2*d)/H^4 := by
  intro a S H
  let K := S*(2*u*a)^(2*d)/H^4
  let F (t : ℝ) := 2*t*poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd (2*t)
  let G (t : ℝ) := (2*K)*t
  have ha : 0 ≤ a := by unfold a; positivity [poissonSwitchVarianceRate_pos]
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨hFI,hFE⟩ := intervalIntegrable_and_integral_gammaQuadrature_log_bias N hd hu
  change IntervalIntegrable F volume 0 u at hFI
  change (∫ t in 0..u, F t) = _ at hFE
  have hG : IntervalIntegrable G volume 0 u := (show Continuous G by unfold G; fun_prop).intervalIntegrable _ _
  have hPoint (t : ℝ) (ht : t ∈ Icc (0:ℝ) u) : F t ≤ G t := by
    have ht₀ : 0 ≤ 2*t := mul_nonneg (by norm_num) ht.1
    have hPow : (2*t*a)^(2*d) ≤ (2*u*a)^(2*d) :=
      pow_le_pow_left₀ (mul_nonneg ht₀ ha)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) ha) _
    have h := poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_le_factorial N hd ht₀
    have h' := h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hS) (pow_nonneg (by positivity) 4))
    exact (mul_le_mul_of_nonneg_left h' ht₀).trans_eq (by unfold G K; ring)
  have hGE : (∫ t in 0..u, G t) = u^2*S*(2*u*a)^(2*d)/H^4 := by
    unfold G K
    rw [intervalIntegral.integral_const_mul,integral_id,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    ring
  rw [← hFE,← hGE]
  exact intervalIntegral.integral_mono_on hu hFI hG hPoint

set_option maxHeartbeats 3800000 in
theorem tendsto_scaled_gammaQuadrature_logBias_in_order
    (N : ℕ) {u q : ℝ} (hu : 0 ≤ u) (hq : 0 < q) :
    Tendsto (fun d : ℕ ↦ (Real.log (poissonSwitchBridgeEnergyLaplace u)-
      Real.log (poissonSwitchBridgeEnergyGammaQuadratureLaplace u N (Nat.succ_pos d)))/q^(d+1))
      atTop (𝓝 0) := by
  let a := poissonSwitchVarianceRate/Real.pi^2
  let B := (2*u*a)^2/q
  let S := poissonSwitchBridgeSineVariancePowerTail 2 N
  have hB : 0 ≤ B := div_nonneg (sq_nonneg _) hq.le
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ sq_nonneg _
  have hSucc : Tendsto (fun d : ℕ ↦ d+1) atTop atTop :=
    tendsto_atTop_mono (fun d ↦ Nat.le_succ d) tendsto_id
  have hAB := ((Real.summable_pow_div_factorial B).tendsto_atTop_zero.comp hSucc).const_mul (u^2*S)
  have hZero : Tendsto (fun d : ℕ ↦ (u^2*S)*(B^(d+1)/((d+1).factorial:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using hAB
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZero
  · intro d
    exact div_nonneg (poissonSwitchBridgeEnergyGammaQuadratureLogBias_le_geometric N (Nat.succ_pos d) hu).1
      (pow_nonneg hq.le _)
  intro d
  let e := d+1
  let F := (e.factorial:ℝ)
  let H := (((N+1).ascFactorial e : ℕ):ℝ)
  let S' := poissonSwitchBridgeSineVariancePowerTail 2 (N+e)
  have hF : 0 < F := by unfold F; exact_mod_cast Nat.factorial_pos e
  have hF₁ : 1 ≤ F := by unfold F; exact_mod_cast Nat.factorial_pos e
  have hH : F ≤ H := by
    unfold F H
    exact_mod_cast (show e.factorial ≤ (N+1).ascFactorial e from by
      rw [← Nat.one_ascFactorial]
      exact Nat.ascFactorial_le e (Nat.succ_pos N))
  have hPow : F ≤ H^4 := by
    have hH₁ := hF₁.trans hH
    have h := pow_le_pow_right₀ hH₁ (show (1:ℕ) ≤ 4 by decide)
    exact hH.trans (by simpa only [pow_one] using h)
  have hV : S' ≤ S := by
    apply (summable_poissonSwitchBridgeSineVariance_pow_tail (q:=2) (by decide) (N+e)).tsum_le_tsum _
      (summable_poissonSwitchBridgeSineVariance_pow_tail (q:=2) (by decide) N)
    intro k
    exact pow_le_pow_left₀ (poissonSwitchBridgeSineVariance_pos _).le
      (strictAnti_poissonSwitchBridgeSineVariance.antitone (show N+k ≤ N+e+k by omega)) 2
  calc
    _ ≤ (u^2*S'*(2*u*a)^(2*e)/H^4)/q^e :=
      div_le_div_of_nonneg_right (poissonSwitchBridgeEnergyGammaQuadratureLogBias_le_factorial N
        (Nat.succ_pos d) hu) (pow_nonneg hq.le _)
    _ = u^2*S'*(B^e/H^4) := by
      unfold B
      rw [pow_mul (2*u*a) 2 e,div_pow]
      ring
    _ ≤ u^2*S*(B^e/F) := by
      have h₁ := mul_le_mul_of_nonneg_left hV (sq_nonneg u)
      have h₂ := div_le_div_of_nonneg_left (pow_nonneg hB e) hF hPow
      exact mul_le_mul h₁ h₂ (div_nonneg (pow_nonneg hB _) (pow_nonneg (hF.le.trans hH) _))
        (mul_nonneg (sq_nonneg _) hS)

end NHBandPoisson.PlanarPoissonSample
