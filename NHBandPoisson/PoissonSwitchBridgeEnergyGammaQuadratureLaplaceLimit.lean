module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureBiasBounds
public import NHBandPoisson.ScaledLogDifferenceLimit
public import NHBandPoisson.LaplaceTestTailBound
public import NHBandPoisson.SwitchProfileEnergyLaplaceLimit

/-! The exact positive Laplace-bias rate is N raised to minus (4d+3)
for every fixed positive number d of gamma components. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_scaled_log_laplace_sub_log_gammaQuadratureLaplace
    {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    let v := poissonSwitchBridgeEnergyGammaQuadratureDefectLimit d
    let K := poissonSwitchBridgeEnergyGammaQuadratureLaplaceCoefficient d u
    Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*(Real.log (poissonSwitchBridgeEnergyLaplace u)-
      Real.log (poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd))) atTop (𝓝 (K*v)) := by
  intro v K
  let E (N : ℕ) := poissonSwitchBridgeEnergyGammaQuadratureDefect N hd
  let M (N : ℕ) := poissonSwitchBridgeEnergyGammaQuadratureBiasBound N d (2*u)
  have hE : Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*E N) atTop (𝓝 v) :=
    (tendsto_scaled_poissonSwitchBridgeEnergyGammaQuadratureDefect hd).2
  have hM : Tendsto M atTop (𝓝 1) := by
    have h := tendsto_poissonSwitchBridgeSineVariance
    have h₁ := (h.const_mul (2*(2*u))).const_add 1
    have h₂ := (h.const_mul (2*u)).const_add 1
    simpa only [M,poissonSwitchBridgeEnergyGammaQuadratureBiasBound,mul_zero,add_zero,one_pow,one_mul] using
      (h₁.pow (2*d)).mul h₂
  have hK : Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*(K*E N)) atTop (𝓝 (K*v)) :=
    (hE.const_mul K).congr (fun _ ↦ by ring)
  have hL : Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*(K*E N/M N)) atTop (𝓝 (K*v)) := by
    have h := hK.div hM one_ne_zero
    rw [div_one] at h
    exact h.congr fun N ↦ by
      change (N:ℝ)^(4*d+3)*(K*E N)/M N = (N:ℝ)^(4*d+3)*(K*E N/M N)
      rw [mul_div_assoc]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL hK
    (fun N ↦ mul_le_mul_of_nonneg_left (poissonSwitchBridgeEnergyGammaQuadratureLogBias_bounds N hd hu).1 (by positivity))
    (fun N ↦ mul_le_mul_of_nonneg_left (poissonSwitchBridgeEnergyGammaQuadratureLogBias_bounds N hd hu).2 (by positivity))

theorem tendsto_scaled_laplace_sub_gammaQuadratureLaplace {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    let v := poissonSwitchBridgeEnergyGammaQuadratureDefectLimit d
    let K := poissonSwitchBridgeEnergyGammaQuadratureLaplaceCoefficient d u
    Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*(poissonSwitchBridgeEnergyLaplace u-
      poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd)) atTop (𝓝 (poissonSwitchBridgeEnergyLaplace u*(K*v))) := by
  intro v K
  let q := 4*d+3
  have hInv : Tendsto (fun N : ℕ ↦ ((N:ℝ)^q)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hq : q ≠ 0 := by unfold q; omega
    simpa only [inv_pow,zero_pow hq] using h.pow q
  refine tendsto_mul_fixed_sub_of_tendsto_mul_log_fixed_sub (poissonSwitchBridgeEnergyLaplace_pos hu)
    (Eventually.of_forall (fun N ↦ mul_pos (poissonSwitchBridgeEnergyPartialLaplace_pos hu N) (Real.exp_pos _)))
    ?_ hInv (tendsto_scaled_log_laplace_sub_log_gammaQuadratureLaplace hd hu)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact pow_ne_zero _ (by exact_mod_cast hN.ne')

theorem ae_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw_nonneg
    (N : ℕ) {d : ℕ} (hd : 0 < d) :
    ∀ᵐ t ∂(poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd : Measure ℝ), 0 ≤ t := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let ν := (poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd : Measure ℝ)
  let c := (4/Real.pi)⁻¹
  let X := poissonSwitchBridgeEnergyPartialSum N
  let F (p : C(unitInterval, ℝ) × ℝ) := c*(X p.1+p.2)
  have hF : Measurable F :=
    (((continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.comp measurable_fst).add measurable_snd).const_mul _
  change ∀ᵐ x ∂(μ.prod ν).map F, 0 ≤ x
  refine (ae_map_iff hF.aemeasurable measurableSet_Ici).mpr ?_
  have hS := (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae
    (ae_poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw_nonneg N hd)
  filter_upwards [hS] with p hp
  exact mul_nonneg (by unfold c; positivity)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hp)

theorem exists_pos_eventually_gammaQuadrature_tail_error_ge_scaled_power {d : ℕ} (hd : 0 < d) :
    ∃ c > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∃ x : ℝ,
      c/(N:ℝ)^(4*d+3) <
        |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x)-
          (poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd : Measure ℝ).real (Ioi x)| := by
  let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
  let P (N : ℕ) := (poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd : Measure ℝ)
  let u := 4/Real.pi
  let v := poissonSwitchBridgeEnergyGammaQuadratureDefectLimit d
  let K := poissonSwitchBridgeEnergyGammaQuadratureLaplaceCoefficient d 1
  let κ := poissonSwitchBridgeEnergyLaplace 1*(K*v)
  let L (ν : Measure ℝ) := ∫ x, Real.exp (-u*x) ∂ν
  have hu : 0 < u := by unfold u; positivity
  have hV : 0 < v := (tendsto_scaled_poissonSwitchBridgeEnergyGammaQuadratureDefect hd).1
  have hK : 0 < K := by unfold K poissonSwitchBridgeEnergyGammaQuadratureLaplaceCoefficient; positivity
  have hκ : 0 < κ := mul_pos (poissonSwitchBridgeEnergyLaplace_pos zero_le_one) (mul_pos hK hV)
  refine ⟨κ/2,half_pos hκ,?_⟩
  have hT : Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*(L Q-L (P N))) atTop (𝓝 κ) := by
    unfold L Q P
    simp_rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw hu.le,
      integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw _ hd hu.le]
    change Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*(poissonSwitchBridgeEnergyLaplace (u/u)-
      poissonSwitchBridgeEnergyGammaQuadratureLaplace (u/u) N hd)) atTop (𝓝 κ)
    rw [div_self hu.ne']
    exact tendsto_scaled_laplace_sub_gammaQuadratureLaplace hd zero_le_one
  filter_upwards [hT.eventually (lt_mem_nhds (half_lt_self hκ)),eventually_gt_atTop (0:ℕ)] with N hN hn₀
  by_contra! h
  have hh : |L Q-L (P N)| ≤ (κ/2)/(N:ℝ)^(4*d+3) :=
    abs_integral_exp_neg_mul_sub_le_of_uniform_tail Q (P N)
      ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg
      (ae_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw_nonneg N hd) hu h
  have hn : 0 < (N:ℝ)^(4*d+3) := pow_pos (by exact_mod_cast hn₀) _
  have hLe := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) hn.le
  rw [mul_div_cancel₀ _ hn.ne'] at hLe
  exact hN.not_ge hLe

end NHBandPoisson.PlanarPoissonSample
