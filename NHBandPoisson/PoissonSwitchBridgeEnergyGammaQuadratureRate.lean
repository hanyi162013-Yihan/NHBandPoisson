module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadrature
public import NHBandPoisson.ScaledPolynomialMomentDeterminant
public import NHBandPoisson.BridgeVarianceLimitPolynomialMoment

/-! The first unmatched sine-variance moment has a strictly positive
scaled limit for every fixed positive number of quadrature nodes. -/

@[expose] public noncomputable section

open Filter Polynomial
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyGammaQuadratureDefect (N : ℕ) {d : ℕ} (hd : 0 < d) : ℝ :=
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  poissonSwitchBridgeEnergyVarianceMoment N (Q.nodal*Q.nodal)

theorem poissonSwitchBridgeEnergyGammaQuadratureDefect_pos (N : ℕ) {d : ℕ} (hd : 0 < d) :
    0 < poissonSwitchBridgeEnergyGammaQuadratureDefect N hd :=
  (poissonSwitchBridgeEnergyGammaQuadrature_moment_defect N hd).2

def poissonSwitchBridgeEnergyGammaQuadratureDefectLimit (d : ℕ) : ℝ :=
  let a := poissonSwitchVarianceRate/Real.pi^2
  let A := bridgeVarianceLimitPolynomialMoment a
  (realPolynomialMomentGram (leadingPolynomialMomentIndex d) A).det/
    (realPolynomialMomentGram (Fin.val : Fin d → ℕ) A).det

theorem tendsto_scaled_poissonSwitchBridgeEnergyGammaQuadratureDefect
    {d : ℕ} (hd : 0 < d) :
    let v := poissonSwitchBridgeEnergyGammaQuadratureDefectLimit d
    0 < v ∧ Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*poissonSwitchBridgeEnergyGammaQuadratureDefect N hd)
      atTop (𝓝 v) := by
  let L := poissonSwitchBridgeEnergyVarianceMoment
  let a := poissonSwitchVarianceRate/Real.pi^2
  let A := bridgeVarianceLimitPolynomialMoment a
  let Q (N : ℕ) := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let p (N : ℕ) := (Q N).nodal
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (by positivity)
  refine tendsto_scaled_orthogonalPolynomialSquareMoment L A
    (fun f hf ↦ bridgeVarianceLimitPolynomialMoment_mul_self_pos ha hf) ?_ hd p
    (fun N ↦ (Q N).monic_nodal) (fun N ↦ (Q N).natDegree_nodal) ?_
  · intro j
    simp_rw [L,poissonSwitchBridgeEnergyVarianceMoment_X_pow,A,bridgeVarianceLimitPolynomialMoment_X_pow]
    have he : 2*(j+2)-1 = 2*j+3 := by omega
    simpa only [he] using tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=j+2) (by omega)
  · intro N q hq
    by_cases hq₀ : q = 0
    · rw [hq₀,mul_zero,map_zero]
    have hpd : (p N).natDegree = d := (Q N).natDegree_nodal
    have hqd : q.natDegree < d := (natDegree_lt_iff_degree_lt hq₀).mpr hq
    have he : (p N*q).degree < ((2*d:ℕ) : WithBot ℕ) := by
      have h₀ := mul_ne_zero (Q N).monic_nodal.ne_zero hq₀
      rw [degree_eq_natDegree h₀,natDegree_mul (Q N).monic_nodal.ne_zero hq₀,hpd]
      have he : d+q.natDegree < 2*d := by omega
      exact WithBot.coe_lt_coe.mpr he
    have h := (Q N).exactness (p N*q) he
    rw [h]
    apply Finset.sum_eq_zero
    intro x hx
    rw [eval_mul,(Q N).eval_nodal_at_node hx,zero_mul,mul_zero]

end NHBandPoisson.PlanarPoissonSample
