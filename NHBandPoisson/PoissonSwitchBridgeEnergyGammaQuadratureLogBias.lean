module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureLaplace
public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureResolvent
public import NHBandPoisson.PoissonSwitchBridgeEnergyLogResolventIntegral

/-! Every positive number of gamma components gives a strictly smaller
Laplace transform than the exact bridge at positive arguments. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped Interval ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem intervalIntegrable_and_integral_gammaQuadrature_log_bias
    (N : ℕ) {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    let F (t : ℝ) := 2*t*poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd (2*t)
    IntervalIntegrable F volume 0 u ∧
      (∫ t in 0..u, F t) = Real.log (poissonSwitchBridgeEnergyLaplace u)-
        Real.log (poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd) := by
  intro F
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let G (t : ℝ) := 2*t*(∑' k : ℕ, (x k)^2/(1+2*t*x k))
  let H (t : ℝ) := 2*t*(∑ y ∈ Q.nodes, Q.weight y/(1+2*t*y))
  obtain ⟨hG,hGE⟩ := intervalIntegrable_and_integral_poissonSwitchBridgeEnergy_log_resolvent hu N
  obtain ⟨hH,hHE⟩ := intervalIntegrable_and_integral_gammaQuadrature_log_resolvent N hd hu
  have he (t : ℝ) : F t = G t-H t := by
    unfold F G H x poissonSwitchBridgeEnergyGammaQuadratureResolventDefect
    ring
  have hGI : IntervalIntegrable G volume 0 u := hG
  have hHI : IntervalIntegrable H volume 0 u := hH
  refine ⟨(hGI.sub hHI).congr (fun t _ ↦ (he t).symm),?_⟩
  simp_rw [he]
  rw [intervalIntegral.integral_sub hGI hHI]
  change (∫ t in 0..u, G t) = _ at hGE
  change (∫ t in 0..u, H t) = _ at hHE
  rw [hGE,hHE]
  ring

theorem poissonSwitchBridgeEnergyGammaQuadratureLaplace_lt (N : ℕ) {d : ℕ}
    (hd : 0 < d) {u : ℝ} (hu : 0 < u) :
    poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd < poissonSwitchBridgeEnergyLaplace u := by
  let F (t : ℝ) := 2*t*poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd (2*t)
  let μ := volume.restrict (Ioc (0:ℝ) u)
  obtain ⟨hF,hEq⟩ := intervalIntegrable_and_integral_gammaQuadrature_log_bias N hd hu.le
  have hPos (t : ℝ) (ht : t ∈ Ioc (0:ℝ) u) : 0 < F t :=
    mul_pos (by positivity [ht.1]) (poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_pos N hd
      (by positivity [ht.1]))
  have hI : Integrable F μ := hF.1
  have hAe : 0 ≤ᵐ[μ] F := (ae_restrict_mem measurableSet_Ioc).mono (fun t ht ↦ (hPos t ht).le)
  have hSupport : Ioc (0:ℝ) u ⊆ support F := fun t ht ↦ (hPos t ht).ne'
  have hM : 0 < μ (Ioc 0 u) := by
    unfold μ
    rw [Measure.restrict_apply_self,Real.volume_Ioc,sub_zero]
    exact ENNReal.ofReal_pos.mpr hu
  have h := (integral_pos_iff_support_of_nonneg_ae hAe hI).mpr (hM.trans_le (measure_mono hSupport))
  change 0 < ∫ t in Ioc (0:ℝ) u, F t at h
  rw [← intervalIntegral.integral_of_le hu.le] at h
  change (∫ t in 0..u, F t) = _ at hEq
  rw [hEq] at h
  have hp : 0 < poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd :=
    mul_pos (poissonSwitchBridgeEnergyPartialLaplace_pos hu.le N) (Real.exp_pos _)
  exact (Real.log_lt_log_iff hp (poissonSwitchBridgeEnergyLaplace_pos hu.le)).mp (sub_pos.mp h)

end NHBandPoisson.PlanarPoissonSample
