module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureLogBias
public import NHBandPoisson.RealPolynomialReciprocalApproximation

/-! At a fixed retained mode count, increasing the gamma order
gives a geometric error bound on each bounded Laplace parameter interval. -/

@[expose] public noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Interval Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyGammaQuadratureGeometricRatio (N : ℕ) (b : ℝ) : ℝ :=
  let U := 2*poissonSwitchBridgeSineVariance N
  b*U/(1+b*U)

theorem poissonSwitchBridgeEnergyGammaQuadratureGeometricRatio_mem (N : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    poissonSwitchBridgeEnergyGammaQuadratureGeometricRatio N b ∈ Ico (0:ℝ) 1 := by
  let U := 2*poissonSwitchBridgeSineVariance N
  have h : 0 ≤ b*U := mul_nonneg hb (by unfold U; positivity [poissonSwitchBridgeSineVariance_pos N])
  exact ⟨div_nonneg h (by positivity),
    (div_lt_one (by positivity : 0 < 1+b*U)).mpr (lt_one_add _)⟩

theorem poissonSwitchBridgeEnergyGammaQuadratureGeometricRatio_mono (N : ℕ) {b B : ℝ}
    (hb : 0 ≤ b) (hB : b ≤ B) :
    poissonSwitchBridgeEnergyGammaQuadratureGeometricRatio N b ≤
      poissonSwitchBridgeEnergyGammaQuadratureGeometricRatio N B := by
  let U := 2*poissonSwitchBridgeSineVariance N
  have hU : 0 ≤ U := by unfold U; positivity [poissonSwitchBridgeSineVariance_pos N]
  have hB₀ : 0 ≤ B := hb.trans hB
  have h : b*U ≤ B*U := mul_le_mul_of_nonneg_right hB hU
  change b*U/(1+b*U) ≤ B*U/(1+B*U)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [h]

set_option maxHeartbeats 2600000 in
theorem poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_le_geometric
    (N : ℕ) {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) :
    let S := poissonSwitchBridgeSineVariancePowerTail 2 N
    let q := poissonSwitchBridgeEnergyGammaQuadratureGeometricRatio N b
    0 ≤ poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd b ∧
      poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd b ≤ S*q^(2*d) := by
  intro S q
  let U := 2*poissonSwitchBridgeSineVariance N
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let x := poissonSwitchBridgeTailSineVariance N
  let w (k : ℕ) := (x k)^2
  let f (t : ℝ) := (1+b*t)⁻¹
  have hU : 0 ≤ U := by unfold U; positivity [poissonSwitchBridgeSineVariance_pos N]
  have hx (k : ℕ) : x k ∈ Icc (0:ℝ) U :=
    ⟨(poissonSwitchBridgeTailSineVariance_interior N k).1.le,
      (poissonSwitchBridgeTailSineVariance_interior N k).2.le⟩
  obtain ⟨P,hP,hError⟩ := exists_polynomial_reciprocal_approximation hU hb (m:=2*d) (by omega)
  let e (t : ℝ) := f t-P.eval t
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) U) : 0 ≤ e t ∧ e t ≤ q^(2*d) := hError t ht
  have hW (k : ℕ) : 0 ≤ w k := sq_nonneg _
  have hWS : Summable w := summable_poissonSwitchBridgeTailSineVariance_sq N
  have hPoly : Summable (fun k ↦ w k*P.eval (x k)) := summable_weighted_polynomial_eval hx hWS P
  have hBound : Summable (fun k ↦ w k*q^(2*d)) := hWS.mul_right _
  have hRem : Summable (fun k ↦ w k*e (x k)) :=
    hBound.of_nonneg_of_le (fun k ↦ mul_nonneg (hW k) (he _ (hx k)).1)
      (fun k ↦ mul_le_mul_of_nonneg_left (he _ (hx k)).2 (hW k))
  have hExact := Q.exactness P hP
  change (∑' k, w k*P.eval (x k)) = ∑ t ∈ Q.nodes, Q.weight t*P.eval t at hExact
  have hTerms (t z : ℝ) : z/(1+b*t) = z*P.eval t+z*e t := by
    unfold e f
    rw [div_eq_mul_inv,mul_sub]
    ring
  have hSplit : poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd b =
      (∑' k, w k*e (x k))-(∑ t ∈ Q.nodes, Q.weight t*e t) := by
    change (∑' k, w k/(1+b*x k))-(∑ t ∈ Q.nodes, Q.weight t/(1+b*t)) = _
    simp_rw [hTerms,hPoly.tsum_add hRem,Finset.sum_add_distrib,hExact]
    ring
  constructor
  · rcases hb.eq_or_lt with rfl | hb'
    · rw [poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_eq N hd le_rfl]
      simp [zero_pow (show 2*d ≠ 0 by omega)]
    · exact (poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_pos N hd hb').le
  · rw [hSplit]
    have hFinite : 0 ≤ ∑ t ∈ Q.nodes, Q.weight t*e t := Finset.sum_nonneg fun t ht ↦
      mul_nonneg (Q.weight_pos t ht).le (he t ⟨(Q.nodes_mem t ht).1.le,(Q.nodes_mem t ht).2.le⟩).1
    apply (sub_le_self _ hFinite).trans
    change (∑' k, w k*e (x k)) ≤ (∑' k, w k)*q^(2*d)
    rw [← tsum_mul_right]
    exact hRem.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (he _ (hx k)).2 (hW k)) hBound

set_option maxHeartbeats 2700000 in
theorem poissonSwitchBridgeEnergyGammaQuadratureLogBias_le_geometric
    (N : ℕ) {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    let S := poissonSwitchBridgeSineVariancePowerTail 2 N
    let q := poissonSwitchBridgeEnergyGammaQuadratureGeometricRatio N (2*u)
    let B := Real.log (poissonSwitchBridgeEnergyLaplace u)-
      Real.log (poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd)
    0 ≤ B ∧ B ≤ u^2*S*q^(2*d) := by
  intro S q B
  let F (t : ℝ) := 2*t*poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd (2*t)
  let G (t : ℝ) := (S*q^(2*d)*2)*t
  have hG : IntervalIntegrable G volume 0 u := (show Continuous G by unfold G; fun_prop).intervalIntegrable _ _
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨hFI,hFE⟩ := intervalIntegrable_and_integral_gammaQuadrature_log_bias N hd hu
  change IntervalIntegrable F volume 0 u at hFI
  change (∫ t in 0..u, F t) = B at hFE
  have hPoint (t : ℝ) (ht : t ∈ Icc (0:ℝ) u) : 0 ≤ F t ∧ F t ≤ G t := by
    have ht₀ : 0 ≤ 2*t := mul_nonneg (by norm_num) ht.1
    have hq₀ := (poissonSwitchBridgeEnergyGammaQuadratureGeometricRatio_mem N ht₀).1
    have hq := poissonSwitchBridgeEnergyGammaQuadratureGeometricRatio_mono N ht₀
      (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 2))
    have h := poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_le_geometric N hd ht₀
    have hPow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀ hq (2*d)) hS
    exact ⟨mul_nonneg ht₀ h.1,
      (mul_le_mul_of_nonneg_left (h.2.trans hPow) ht₀).trans_eq (by unfold G; ring)⟩
  have hGE : (∫ t in 0..u, G t) = u^2*S*q^(2*d) := by
    unfold G
    rw [intervalIntegral.integral_const_mul,integral_id,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    ring
  rw [← hFE,← hGE]
  exact ⟨intervalIntegral.integral_nonneg hu (fun t ht ↦ (hPoint t ht).1),
    intervalIntegral.integral_mono_on hu hFI hG (fun t ht ↦ (hPoint t ht).2)⟩

theorem tendsto_poissonSwitchBridgeEnergyGammaQuadratureLaplace_in_order
    (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ ↦ poissonSwitchBridgeEnergyGammaQuadratureLaplace u N (Nat.succ_pos d))
      atTop (𝓝 (poissonSwitchBridgeEnergyLaplace u)) := by
  let q := poissonSwitchBridgeEnergyGammaQuadratureGeometricRatio N (2*u)
  let S := poissonSwitchBridgeSineVariancePowerTail 2 N
  let L := poissonSwitchBridgeEnergyLaplace u
  let A (d : ℕ) := poissonSwitchBridgeEnergyGammaQuadratureLaplace u N (Nat.succ_pos d)
  let B (d : ℕ) := Real.log L-Real.log (A d)
  have hq := poissonSwitchBridgeEnergyGammaQuadratureGeometricRatio_mem N (b:=2*u) (by positivity)
  have h2 : Tendsto (fun d : ℕ ↦ 2*(d+1)) atTop atTop :=
    tendsto_atTop_mono (fun d ↦ by change d ≤ 2*(d+1); omega) tendsto_id
  have hGeom : Tendsto (fun d : ℕ ↦ u^2*S*q^(2*(d+1))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,q] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).comp h2).const_mul (u^2*S)
  have hB : Tendsto B atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGeom
      (fun d ↦ (poissonSwitchBridgeEnergyGammaQuadratureLogBias_le_geometric N (Nat.succ_pos d) hu).1)
      (fun d ↦ (poissonSwitchBridgeEnergyGammaQuadratureLogBias_le_geometric N (Nat.succ_pos d) hu).2)
  have hLog : Tendsto (fun d ↦ Real.log L-B d) atTop (𝓝 (Real.log L)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hB
  have h := Real.continuous_exp.continuousAt.tendsto.comp hLog
  rw [Real.exp_log (poissonSwitchBridgeEnergyLaplace_pos hu)] at h
  refine h.congr fun d ↦ ?_
  change Real.exp (Real.log L-(Real.log L-Real.log (A d))) = A d
  rw [sub_sub_cancel,Real.exp_log]
  exact mul_pos (poissonSwitchBridgeEnergyPartialLaplace_pos hu N) (Real.exp_pos _)

end NHBandPoisson.PlanarPoissonSample
