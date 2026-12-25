module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureExactTail
public import NHBandPoisson.PoissonSwitchBridgeEnergyProfilesFromComparison

/-! The general gamma quadrature has a signed threshold profile
at rate N raised to minus (4d+3), uniformly and in L¹. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem exists_scaled_gammaQuadrature_tail_profiles {d : ℕ} (hd : 0 < d) :
    let c := (4/Real.pi)⁻¹
    let b := -(poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
      poissonSwitchBridgeEnergyGammaQuadratureDefectLimit d)
    let F (N : ℕ) (x : ℝ) :=
      (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x)-
      (poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd : Measure ℝ).real (Ioi x)
    ∃ D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) (2*d+1),
      (∀ N, Integrable (F N)) ∧
      TendstoUniformly (fun (N : ℕ) x ↦ (N:ℝ)^(4*d+3)*F N x) (fun x ↦ b*D.value (2*d+1) (x/c)) atTop ∧
      Tendsto (fun N : ℕ ↦ ∫ x, |(N:ℝ)^(4*d+3)*F N x-b*D.value (2*d+1) (x/c)|) atTop (𝓝 0) := by
  intro c b F
  let K := poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d
  let R (N : ℕ) := poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw N hd
  let q (N : ℕ) := -(K*poissonSwitchBridgeEnergyGammaQuadratureDefect N hd)
  have hc : 0 < c := by unfold c; positivity
  have hA : Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*q N) atTop (𝓝 b) := by
    have h := ((tendsto_scaled_poissonSwitchBridgeEnergyGammaQuadratureDefect hd).2.const_mul K).neg
    exact h.congr fun N ↦ by unfold q; ring
  obtain ⟨D,hU,hL⟩ := exists_scaled_switchBridgeEnergy_tail_profiles_of_exact_comparison (2*d+1) (4*d+3) hc R F q
    (fun N ↦ ae_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw_nonneg N hd)
    (fun N ↦ (integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw_le N hd).1)
    (tendsto_mean_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw hd) hA
    (fun N ↦ measureReal_poissonCountNormalizedSwitchBridgeEnergy_sub_gammaQuadratureLaw N hd)
  refine ⟨D,fun N ↦ ?_,hU,hL⟩
  exact integrable_normalized_tail_sub_with_remainder N (poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd)
    (ae_poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw_nonneg N hd)
    (integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd).1

end NHBandPoisson.PlanarPoissonSample
