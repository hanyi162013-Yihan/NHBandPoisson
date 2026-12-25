module

public import NHBandPoisson.CrossoverCenterWindowMoments
public import NHBandPoisson.WindowLinearStatisticMoments
public import NHBandPoisson.FactorialWindowLimitExpansion

/-! The first and second moment identities of the stationary center
process on bounded Borel windows. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem IsCrossoverCenterPointProcess.integral_planarLinearStatistic
    {τ : ℝ} (hτ : 0<τ) {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν)
    {B : Set ℂ} (hB : MeasurableSet B) (hBd : Bornology.IsBounded B)
    {f : ℂ→ℝ} (hf : Measurable f) (hf₀ : ∀ z,0≤f z) {C : ℝ} (hC : ∀ z,f z≤C) :
    (∫ p,planarLinearStatistic f p ∂(ν:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)) =
      ∫ x,f (x 0)*crossoverCenterCanonicalFactorialDensity 0 hτ x ∂windowTupleMeasure (volume.restrict B) 1 := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule 0 hτ
  let l n := 1+L n
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hL
  have hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+id n:ℕ):ℝ))) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one,Nat.zero_add,id_eq] using hRatio
  let U (p : PlanarVagueMeasure) := p.restrict B
  let μ n := bandWindowStateLaw (matrixLaw (1+n) (l n+1)) (Real.sqrt ((l n+1:ℝ)*(1+n:ℕ))) 0 B
  let r n := crossoverCenterWindowFiniteDensityFamily (l n) (1+n) 1
  let s := crossoverCenterCanonicalFactorialDensity 0 hτ
  have hMeas := measurable_planarLinearStatistic hf hf₀
  have hNonneg (p : PlanarVagueMeasure) : 0≤planarLinearStatistic f p := integral_nonneg hf₀
  have hBound (p : WindowConfigurationState) :
      planarLinearStatistic f (FinitePlanarPoisson.configuration p)≤C*(p.1:ℝ)^1 := by
    rw [pow_one]
    exact planarLinearStatistic_configuration_le hC p
  obtain ⟨hR,hS,hL1,_⟩ := crossoverCenterWindowFactorialData l id hl tendsto_id hτ hA hB hBd
  have hPos : 0<(1:ℕ) := by decide
  have hWeighted := tendsto_integral_weighted_of_L1 (windowTupleMeasure (volume.restrict B) 1) r s
    (hf.comp (measurable_pi_apply 0)) (fun x ↦ (abs_of_nonneg (hf₀ (x 0))).trans_le (hC _))
    ((hR 1 hPos).mono fun _ hn ↦ hn.integrable_density) (hS 1 hPos) (hL1 1 hPos)
  apply tendsto_nhds_unique (hν.integrable_sq_and_tendsto_integral_window hτ l id hl tendsto_id hA
    hB hBd hMeas hNonneg 1 hBound).2
  refine hWeighted.congr' ?_
  filter_upwards [hR 1 hPos] with n hn
  rw [crossoverCenterSpectralLaw_map_restrict _ _ hB,
    integral_map FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable hMeas.aestronglyMeasurable]
  exact (integral_planarLinearStatistic_of_factorialDensity hn hf
    (fun z ↦ (abs_of_nonneg (hf₀ z)).trans_le (hC z))).symm

set_option maxHeartbeats 5500000 in
theorem IsCrossoverCenterPointProcess.integral_product_planarLinearStatistic
    {τ : ℝ} (hτ : 0<τ) {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν)
    {B : Set ℂ} (hB : MeasurableSet B) (hBd : Bornology.IsBounded B)
    {f g : ℂ→ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ z,0≤f z) (hg₀ : ∀ z,0≤g z)
    {C D : ℝ} (hC : ∀ z,f z≤C) (hD : ∀ z,g z≤D) :
    (∫ p,planarLinearStatistic f p * planarLinearStatistic g p
      ∂(ν:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)) =
      (∫ x,f (x 0)*g (x 0)*crossoverCenterCanonicalFactorialDensity 0 hτ x
        ∂windowTupleMeasure (volume.restrict B) 1)+
      (∫ x,(f (x 0)*g (x 1)+f (x 1)*g (x 0))*crossoverCenterCanonicalFactorialDensity 1 hτ x
        ∂windowTupleMeasure (volume.restrict B) 2)/2 := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule 0 hτ
  let l n := 1+L n
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hL
  have hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+id n:ℕ):ℝ))) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one,Nat.zero_add,id_eq] using hRatio
  let r n j := crossoverCenterWindowFiniteDensityFamily (l n) (1+n) j
  let s := crossoverCenterWindowCanonicalDensityFamily hτ
  let a (x : Fin 1→ℂ) := f (x 0)*g (x 0)
  let b (x : Fin 2→ℂ) := f (x 0)*g (x 1)+f (x 1)*g (x 0)
  let H (p : PlanarVagueMeasure) := planarLinearStatistic f p*planarLinearStatistic g p
  have hMeas : Measurable H := (measurable_planarLinearStatistic hf hf₀).mul (measurable_planarLinearStatistic hg hg₀)
  have hNonneg (p : PlanarVagueMeasure) : 0≤H p := mul_nonneg (integral_nonneg hf₀) (integral_nonneg hg₀)
  have hAbs (z w : ℂ) : |f z*g w|≤C*D := by
    rw [abs_of_nonneg (mul_nonneg (hf₀ z) (hg₀ w))]
    exact mul_le_mul (hC z) (hD w) (hg₀ w) ((hf₀ z).trans (hC z))
  have hBound (p : WindowConfigurationState) :
      H (FinitePlanarPoisson.configuration p)≤(C*D)*(p.1:ℝ)^2 := by
    rw [pow_two,mul_mul_mul_comm]
    exact mul_le_mul (planarLinearStatistic_configuration_le hC p) (planarLinearStatistic_configuration_le hD p)
      (integral_nonneg hg₀) (mul_nonneg ((hf₀ 0).trans (hC 0)) (Nat.cast_nonneg _))
  obtain ⟨hR,hS,hL1,_⟩ := crossoverCenterWindowFactorialData l id hl tendsto_id hτ hA hB hBd
  have hPos₁ : 0<(1:ℕ) := by decide
  have hPos₂ : 0<(2:ℕ) := by decide
  have ha : Measurable a := (hf.mul hg).comp (measurable_pi_apply 0)
  have hb : Measurable b := ((hf.comp (measurable_pi_apply 0)).mul (hg.comp (measurable_pi_apply 1))).add
    ((hf.comp (measurable_pi_apply 1)).mul (hg.comp (measurable_pi_apply 0)))
  have h₁ := tendsto_integral_weighted_of_L1 (windowTupleMeasure (volume.restrict B) 1)
    (fun n ↦ r n 1) (s 1) ha (fun x ↦ hAbs (x 0) (x 0))
    ((hR 1 hPos₁).mono fun _ hn ↦ hn.integrable_density) (hS 1 hPos₁) (hL1 1 hPos₁)
  have h₂ := tendsto_integral_weighted_of_L1 (windowTupleMeasure (volume.restrict B) 2)
    (fun n ↦ r n 2) (s 2) hb (fun x ↦ (abs_add_le _ _).trans (add_le_add (hAbs (x 0) (x 1)) (hAbs (x 1) (x 0))))
    ((hR 2 hPos₂).mono fun _ hn ↦ hn.integrable_density) (hS 2 hPos₂) (hL1 2 hPos₂)
  apply tendsto_nhds_unique (hν.integrable_sq_and_tendsto_integral_window hτ l id hl tendsto_id hA
    hB hBd hMeas hNonneg 2 hBound).2
  refine (h₁.add (h₂.div_const 2)).congr' ?_
  filter_upwards [hR 1 hPos₁,hR 2 hPos₂] with n hn hn'
  rw [crossoverCenterSpectralLaw_map_restrict _ _ hB,
    integral_map FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable hMeas.aestronglyMeasurable]
  exact (integral_product_planarLinearStatistic_of_factorialDensities hn hn' hf hg
    (fun z ↦ (abs_of_nonneg (hf₀ z)).trans_le (hC z)) (fun z ↦ (abs_of_nonneg (hg₀ z)).trans_le (hD z))).symm

end NHBandPoisson
