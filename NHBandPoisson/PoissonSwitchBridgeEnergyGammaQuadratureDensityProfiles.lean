module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureDensityDifference
public import NHBandPoisson.PoissonSwitchBridgeEnergyProfilesFromComparison
public import NHBandPoisson.RealDensityDerivativeChainUnique

/-! At every fixed derivative order the scaled error converges to
the corresponding higher derivative of the full bridge-energy density. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem exists_scaled_gammaQuadrature_densityDerivative_profiles {d : ℕ} (hd : 0 < d) (j : ℕ) :
    let k := j+(2*d+2)
    let B := poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
      poissonSwitchBridgeEnergyGammaQuadratureDefectLimit d
    let P := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ)
    let Q (N : ℕ) := (poissonSwitchBridgeEnergyRawLawWithRemainder N
      (poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd) : Measure ℝ)
    let F (N : ℕ) (x : ℝ) := realDensityDerivativeValue P j x-realDensityDerivativeValue (Q N) j x
    ∃ D : RealDensityDerivativeChain P k,
      TendstoUniformly (fun (N : ℕ) x ↦ (N:ℝ)^(4*d+3)*F N x) (fun x ↦ B*D.value k x) atTop ∧
      Tendsto (fun N : ℕ ↦ ∫ x, |(N:ℝ)^(4*d+3)*F N x-B*D.value k x|) atTop (𝓝 0) := by
  intro k B P Q F
  let R (N : ℕ) := poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw N hd
  let A (N : ℕ) := poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd
  let q (N : ℕ) := poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
    poissonSwitchBridgeEnergyGammaQuadratureDefect N hd
  have hT : Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*q N) atTop (𝓝 B) :=
    ((tendsto_scaled_poissonSwitchBridgeEnergyGammaQuadratureDefect hd).2.const_mul
      (poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d)).congr fun N ↦ by unfold q; ring
  have hExact (N : ℕ) (D : RealDensityDerivativeChain P k)
      (DN : RealDensityDerivativeChain (poissonSwitchBridgeEnergyPartialRawLaw N : Measure ℝ) k)
      (x : ℝ) : F N x = q N*(DN.add_independentProbabilityLaw (R N)).value k (x/(1:ℝ)) := by
    let DA := DN.add_independentProbabilityLaw (A N)
    have hj : j ≤ k := Nat.le_add_right _ _
    have hP := realDensityDerivativeValue_eq_of_chain D hj
    have hQ := realDensityDerivativeValue_eq_of_chain DA hj
    change realDensityDerivativeValue (Q N) j = DA.value j at hQ
    change realDensityDerivativeValue P j x-realDensityDerivativeValue (Q N) j x = _
    rw [hP,hQ,div_one]
    exact value_poissonSwitchBridgeEnergyRawLaw_sub_gammaQuadratureRawLaw N hd le_rfl D DN x
  obtain ⟨D,hU,hL⟩ := exists_scaled_switchBridgeEnergy_tail_profiles_of_exact_comparison
    k (4*d+3) (c:=1) (b:=B) zero_lt_one R F q
    (fun N ↦ ae_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw_nonneg N hd)
    (fun N ↦ (integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw_le N hd).1)
    (tendsto_mean_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw hd) hT hExact
  exact ⟨D,by simpa only [div_one] using hU,by simpa only [div_one] using hL⟩

end NHBandPoisson.PlanarPoissonSample
