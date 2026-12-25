module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureGeometric
public import NHBandPoisson.RealGaussianQuadratureReciprocalMinimum

/-! More gamma components strictly reduce the positive resolvent bias
and the nonnegative mean-matching shift at every fixed mode count. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Polynomial Set
open scoped ENNReal Interval Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem summable_poissonSwitchBridgeTailSineVariance_sq_div_sub (N : ℕ) {z : ℝ} (hz : z ≤ 0) :
    Summable (fun k ↦ (poissonSwitchBridgeTailSineVariance N k)^2/
      (poissonSwitchBridgeTailSineVariance N k-z)) := by
  let x := poissonSwitchBridgeTailSineVariance N
  have hS : Summable x := by
    simpa only [x,pow_one] using summable_poissonSwitchBridgeSineVariance_pow_tail (q:=1) (by decide) N
  have hx (k : ℕ) : 0 < x k := (poissonSwitchBridgeTailSineVariance_interior N k).1
  refine hS.of_nonneg_of_le (fun k ↦ div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hz.trans (hx k).le))) ?_
  intro k
  have h₁ : x k ≤ x k-z := by linarith
  have h := div_le_div_of_nonneg_left (sq_nonneg (x k)) (hx k) h₁
  exact h.trans_eq (by rw [pow_two,mul_div_cancel_right₀ _ (hx k).ne'])

set_option maxHeartbeats 2900000 in
theorem poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_lt_of_order_lt
    (N : ℕ) {d e : ℕ} (hd : 0 < d) (hde : d < e) {b : ℝ} (hb : 0 < b) :
    poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N (hd.trans hde) b <
      poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd b := by
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let R := poissonSwitchBridgeEnergyGammaQuadrature N (hd.trans hde)
  let z := -b⁻¹
  let x := poissonSwitchBridgeTailSineVariance N
  let w (k : ℕ) := (x k)^2
  have hz : z ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr hb.le)
  have hx (k : ℕ) : 0 < x k := (poissonSwitchBridgeTailSineVariance_interior N k).1
  have hTerms (y v : ℝ) : v/(y-z) = b*(v/(1+b*y)) := by
    have hDen : y-z = (1+b*y)/b := by unfold z; field_simp [hb.ne']; ring
    rw [hDen,div_div_eq_mul_div]
    ring
  have hw : Summable w := summable_poissonSwitchBridgeTailSineVariance_sq N
  have hS : Summable (fun k ↦ w k/(x k-z)) :=
    summable_poissonSwitchBridgeTailSineVariance_sq_div_sub N hz
  have h := RealPositiveGaussianQuadrature.reciprocal_defect_lt_of_order_lt
    (poissonSwitchBridgeTailSineVariance_interior N) hw (fun k ↦ sq_pos_of_pos (hx k))
    (poissonSwitchBridgeTailSineVariance_injective N) hd hde Q R hz hS
  simp_rw [hTerms,tsum_mul_left,← Finset.mul_sum,← mul_sub] at h
  change b*poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N (hd.trans hde) b <
    b*poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd b at h
  exact lt_of_not_ge fun he ↦ (not_lt_of_ge (mul_le_mul_of_nonneg_left he hb.le)) h

theorem poissonSwitchBridgeEnergyGammaQuadratureShift_lt_of_order_lt
    (N : ℕ) {d e : ℕ} (hd : 0 < d) (hde : d < e) :
    poissonSwitchBridgeEnergyGammaQuadratureShift N (hd.trans hde) <
      poissonSwitchBridgeEnergyGammaQuadratureShift N hd := by
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let R := poissonSwitchBridgeEnergyGammaQuadrature N (hd.trans hde)
  let x := poissonSwitchBridgeTailSineVariance N
  let w (k : ℕ) := (x k)^2
  have hx (k : ℕ) : 0 < x k := (poissonSwitchBridgeTailSineVariance_interior N k).1
  have he (k : ℕ) : w k/(x k-0) = x k := by
    unfold w
    rw [sub_zero,pow_two,mul_div_cancel_right₀ _ (hx k).ne']
  have hS : Summable (fun k ↦ w k/(x k-0)) :=
    summable_poissonSwitchBridgeTailSineVariance_sq_div_sub N le_rfl
  have h := RealPositiveGaussianQuadrature.reciprocal_defect_lt_of_order_lt
    (poissonSwitchBridgeTailSineVariance_interior N) (summable_poissonSwitchBridgeTailSineVariance_sq N)
    (fun k ↦ sq_pos_of_pos (hx k)) (poissonSwitchBridgeTailSineVariance_injective N)
    hd hde Q R (z:=(0:ℝ)) le_rfl hS
  change ((∑' k, w k/(x k-0))-(∑ t ∈ R.nodes, R.weight t/(t-0))) <
    ((∑' k, w k/(x k-0))-(∑ t ∈ Q.nodes, Q.weight t/(t-0))) at h
  have he' (k : ℕ) : w k/x k = x k := by simpa only [sub_zero] using he k
  simp only [sub_zero,he'] at h
  change poissonSwitchBridgeEnergyOmittedMean N-(∑ t ∈ R.nodes, R.weight t/t) <
    poissonSwitchBridgeEnergyOmittedMean N-(∑ t ∈ Q.nodes, Q.weight t/t)
  rw [poissonSwitchBridgeEnergyOmittedMean_eq_tsum]
  exact h

set_option maxHeartbeats 3500000 in
theorem strictMono_poissonSwitchBridgeEnergyGammaQuadratureLaplace_in_order
    (N : ℕ) {u : ℝ} (hu : 0 < u) :
    StrictMono (fun d : ℕ ↦ poissonSwitchBridgeEnergyGammaQuadratureLaplace u N (Nat.succ_pos d)) := by
  intro d e hde
  let hd := Nat.succ_pos d
  let he := Nat.succ_pos e
  let L := poissonSwitchBridgeEnergyLaplace u
  let A := poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd
  let B := poissonSwitchBridgeEnergyGammaQuadratureLaplace u N he
  let F (t : ℝ) :=
    2*t*poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd (2*t)
  let G (t : ℝ) :=
    2*t*poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N he (2*t)
  let μ := volume.restrict (Ioc (0:ℝ) u)
  obtain ⟨hFI,hFE⟩ := intervalIntegrable_and_integral_gammaQuadrature_log_bias N hd hu.le
  obtain ⟨hGI,hGE⟩ := intervalIntegrable_and_integral_gammaQuadrature_log_bias N he hu.le
  change IntervalIntegrable F volume 0 u at hFI
  change IntervalIntegrable G volume 0 u at hGI
  change (∫ t in 0..u, F t) = Real.log L-Real.log A at hFE
  change (∫ t in 0..u, G t) = Real.log L-Real.log B at hGE
  have hPos (t : ℝ) (ht : t ∈ Ioc (0:ℝ) u) : 0 < F t-G t := by
    unfold F G
    rw [← mul_sub]
    exact mul_pos (by positivity [ht.1]) (sub_pos.mpr
      (poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_lt_of_order_lt N hd
        (Nat.succ_lt_succ hde) (by positivity [ht.1])))
  have hI : Integrable (fun t ↦ F t-G t) μ := hFI.1.sub hGI.1
  have hAe : 0 ≤ᵐ[μ] (fun t ↦ F t-G t) := (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ (hPos t ht).le
  have hSupport : Ioc (0:ℝ) u ⊆ support (fun t ↦ F t-G t) := fun t ht ↦ (hPos t ht).ne'
  have hM : 0 < μ (Ioc 0 u) := by
    unfold μ
    rw [Measure.restrict_apply_self,Real.volume_Ioc,sub_zero]
    exact ENNReal.ofReal_pos.mpr hu
  have h := (integral_pos_iff_support_of_nonneg_ae hAe hI).mpr (hM.trans_le (measure_mono hSupport))
  change 0 < ∫ t in Ioc (0:ℝ) u, F t-G t at h
  rw [← intervalIntegral.integral_of_le hu.le,intervalIntegral.integral_sub hFI hGI,hFE,hGE] at h
  have hA : 0 < A := mul_pos (poissonSwitchBridgeEnergyPartialLaplace_pos hu.le N) (Real.exp_pos _)
  have hB : 0 < B := mul_pos (poissonSwitchBridgeEnergyPartialLaplace_pos hu.le N) (Real.exp_pos _)
  exact (Real.log_lt_log_iff hA hB).mp (by linarith)

end NHBandPoisson.PlanarPoissonSample
