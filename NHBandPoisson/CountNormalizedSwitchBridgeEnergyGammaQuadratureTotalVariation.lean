module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureDensityDifference
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyGammaQuadratureSharp
public import NHBandPoisson.RealDensityTotalVariation
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! The sharp total variation limit is the L¹ norm of the next
density derivative times the positive gamma quadrature coefficient. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem tvDist_poissonCountNormalizedSwitchBridgeEnergyWithRemainder_eq_raw (N : ℕ) (R : ProbabilityMeasure ℝ) :
    tvDist (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
      (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ) =
    tvDist (poissonSwitchBridgeEnergyRawLaw : Measure ℝ)
      (poissonSwitchBridgeEnergyRawLawWithRemainder N R : Measure ℝ) := by
  rw [toMeasure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_map_raw,
    toMeasure_poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw_eq_map_raw]
  let c := (4/Real.pi)⁻¹
  have hc : c ≠ 0 := by unfold c; positivity
  exact tvDist_map_measurableEquiv (poissonSwitchBridgeEnergyRawLaw : Measure ℝ)
    (poissonSwitchBridgeEnergyRawLawWithRemainder N R : Measure ℝ) (MeasurableEquiv.mulLeft₀ c hc)

set_option maxHeartbeats 4700000 in
theorem exists_gammaQuadrature_energy_tvDist_limit {d : ℕ} (hd : 0 < d) :
    let k := 2*d+2
    let b := poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
      poissonSwitchBridgeEnergyGammaQuadratureDefectLimit d
    let P := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
    let Q (N : ℕ) := (poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd : Measure ℝ)
    ∃ D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) k,
      let K := b*(∫ t, |D.value k t|)
      0 < K ∧ Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*tvDist P (Q N)) atTop (𝓝 K) := by
  intro k b P Q
  let R (N : ℕ) := poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw N hd
  let A (N : ℕ) := poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd
  let q (N : ℕ) := poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
    poissonSwitchBridgeEnergyGammaQuadratureDefect N hd
  let r (N : ℕ) := (N:ℝ)^(4*d+3)*q N
  have hq (N : ℕ) : 0 < q N := mul_pos (poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient_pos d)
    (poissonSwitchBridgeEnergyGammaQuadratureDefect_pos N hd)
  have hr : Tendsto r atTop (𝓝 b) :=
    ((tendsto_scaled_poissonSwitchBridgeEnergyGammaQuadratureDefect hd).2.const_mul
      (poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d)).congr fun N ↦ by unfold r q; ring
  have hb : 0 < b := mul_pos (poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient_pos d)
    (tendsto_scaled_poissonSwitchBridgeEnergyGammaQuadratureDefect hd).1
  obtain ⟨D,hD⟩ := exists_switchBridgeEnergy_density_derivativeChains_of_nonnegative_remainder k R
    (fun N ↦ ae_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw_nonneg N hd)
    (fun N ↦ (integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw_le N hd).1)
  let J := D.value k
  let m := ∫ t, |J t|
  let e (N : ℕ) := D.bound k*(poissonSwitchBridgeEnergyOmittedMean N+∫ y, y ∂(R N : Measure ℝ))
  have hJ := D.bounds k le_rfl
  obtain ⟨t,_,ht⟩ := D.exists_pos_value_ne_zero ae_poissonSwitchBridgeEnergyRawLaw_nonneg (Nat.le_refl k)
  have hm : 0 < m := integral_pos_of_integrable_nonneg_nonzero hJ.continuous.abs
    hJ.translation.integrable.abs (fun _ ↦ abs_nonneg _) (abs_ne_zero.mpr ht)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,add_zero,mul_zero] using (tendsto_poissonSwitchBridgeEnergyOmittedMean.add
      (tendsto_mean_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw hd)).const_mul (D.bound k)
  let G (N : ℕ) := (N:ℝ)^(4*d+3)*tvDist P (Q N)
  have hError : ∀ᶠ N in atTop, |G N-r N*m| ≤ r N*e N := by
    filter_upwards [eventually_ge_atTop (4+2*k)] with N hN
    obtain ⟨DN,hDN⟩ := hD N hN
    let DA := DN.add_independentProbabilityLaw (A N)
    let DR := DN.add_independentProbabilityLaw (R N)
    let JN := DR.value k
    have hE : (∫ t, |JN t-J t|) ≤ e N := (hDN k le_rfl).2
    have hExact (x : ℝ) : D.value 0 x-DA.value 0 x = q N*JN x := by
      have h₀ : 0+(2*d+2) ≤ k := by simp only [zero_add,k,le_refl]
      have h := value_poissonSwitchBridgeEnergyRawLaw_sub_gammaQuadratureRawLaw N hd h₀ D DN x
      simpa only [zero_add,DA,A,q,JN,DR,R,k] using h
    have hTV : tvDist P (Q N) = q N*(∫ t, |JN t|) := by
      change tvDist (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
        (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N (A N) : Measure ℝ) = _
      rw [tvDist_poissonCountNormalizedSwitchBridgeEnergyWithRemainder_eq_raw]
      have h := tvDist_eq_integral_abs_sub_of_densityChains D DA
      change tvDist (poissonSwitchBridgeEnergyRawLaw : Measure ℝ)
        (poissonSwitchBridgeEnergyRawLawWithRemainder N (A N) : Measure ℝ) = _ at h
      rw [h]
      simp_rw [hExact,abs_mul,abs_of_pos (hq N),integral_const_mul]
    have hr₀ : 0 ≤ r N := mul_nonneg (by positivity) (hq N).le
    have h := abs_integral_abs_sub_le_integral_abs_sub (DR.bounds k le_rfl).translation.integrable
      hJ.translation.integrable
    unfold G
    rw [hTV,← mul_assoc,show (N:ℝ)^(4*d+3)*q N = r N by rfl,← mul_sub,abs_mul,abs_of_nonneg hr₀]
    exact mul_le_mul_of_nonneg_left (h.trans hE) hr₀
  have hS : Tendsto (fun N ↦ r N*e N) atTop (𝓝 0) := by simpa only [mul_zero] using hr.mul he
  have hSmall : Tendsto (fun N ↦ G N-r N*m) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS
      (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    simpa only [Real.dist_eq,sub_zero] using hError
  refine ⟨D,mul_pos hb hm,?_⟩
  have h := hSmall.add (hr.mul_const m)
  simpa only [sub_add_cancel,zero_add] using h

end NHBandPoisson.PlanarPoissonSample
