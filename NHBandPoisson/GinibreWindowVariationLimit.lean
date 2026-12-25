module

public import NHBandPoisson.FactorialWindowVariation
public import NHBandPoisson.GinibreHadamardBound
public import Mathlib.Topology.Algebra.Order.Floor

/-! Uniform bounded-window convergence in total variation follows from
convergence of every fixed-order factorial density to the Ginibre density. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal

namespace NHBandPoisson

theorem integral_ginibreFactorialDensity_le (σ : Measure ℂ) [IsFiniteMeasure σ] (m : ℕ) :
    (∫ x, ginibreFactorialDensity x ∂windowTupleMeasure σ m) ≤ (σ.real univ / Real.pi)^m := by
  let ψ := windowTupleMeasure σ m
  let _ : IsFiniteMeasure ψ := inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _ : Fin m ↦ σ)))
  have hI : Integrable (fun x : Fin m → ℂ ↦ ginibreFactorialDensity x) ψ :=
    Integrable.of_bound (continuous_ginibreFactorialDensity m).measurable.aestronglyMeasurable
      ((Real.pi⁻¹)^m) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (ginibreFactorialDensity_nonneg x)]
        exact ginibreFactorialDensity_le x)
  have hMass : ψ.real univ = (σ.real univ)^m := by
    simp [ψ,windowTupleMeasure,measureReal_def,Measure.pi_univ,ENNReal.toReal_pow]
  calc
    _ ≤ ∫ _ : Fin m → ℂ, (Real.pi⁻¹)^m ∂ψ :=
      integral_mono hI (integrable_const _) ginibreFactorialDensity_le
    _ = _ := by rw [integral_const,hMass,smul_eq_mul,← mul_pow,div_eq_mul_inv]

theorem eventually_uniform_ginibreWindowTests_of_factorialDensities
    {A : Type*} {centers : Set A}
    (σ : Measure ℂ) [IsFiniteMeasure σ]
    (μ : ℕ → A → Measure WindowConfigurationState) [∀ n a, IsProbabilityMeasure (μ n a)]
    (ν : Measure WindowConfigurationState) [IsProbabilityMeasure ν]
    (r : ℕ → A → (j : ℕ) → (Fin j → ℂ) → ℝ)
    (hR : ∀ j : ℕ, 0 < j → ∀ᶠ n in atTop, ∀ a ∈ centers,
      HasWindowFactorialDensityAt (μ n a) σ j (r n a j))
    (hG : HasWindowFactorialDensities ν σ (fun _ ↦ ginibreFactorialDensity))
    (hL1 : ∀ j : ℕ, 0 < j → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ a ∈ centers,
        (∫ x, |r n a j x - ginibreFactorialDensity x| ∂windowTupleMeasure σ j) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ centers, ∀ f : PlanarVagueMeasure → ℝ, Measurable f →
      (∀ p, 0 ≤ f p ∧ f p ≤ 1) →
      |(∫ p, f (FinitePlanarPoisson.configuration p) ∂μ n a) -
        (∫ p, f (FinitePlanarPoisson.configuration p) ∂ν)| < ε := by
  have hTail : ∀ᶠ m : ℕ in atTop,
      (2 * (σ.real univ / Real.pi))^m / (m.factorial : ℝ) < ε/2 :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * (σ.real univ / Real.pi))).eventually
      (gt_mem_nhds (half_pos hε))
  obtain ⟨m,hm,htail⟩ := ((eventually_gt_atTop (0:ℕ)).and hTail).exists
  let eta := (ε/2)/(m+1:ℝ)
  have hEta : 0 < eta := by dsimp [eta]; positivity
  have hEach : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (m+1), ∀ a ∈ centers,
      factorialThinningDefect σ (r n a) (fun _ ↦ ginibreFactorialDensity) j ≤ eta := by
    apply (Finset.range (m+1)).eventually_all.mpr
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Eventually.of_forall fun _ _ _ ↦ by simpa [factorialThinningDefect] using hEta.le
    let C : ℝ := 2^(j-1)/(j.factorial:ℝ)
    have hC : 0 < C := by dsimp [C]; positivity
    filter_upwards [hL1 j hj (eta/C) (div_pos hEta hC)] with n hn a ha
    have h := mul_le_mul_of_nonneg_left (hn a ha).le hC.le
    have hEq : C * (eta/C) = eta := by field_simp [hC.ne']
    rw [hEq] at h
    rw [factorialThinningDefect,ite_eq_right hj.ne',← div_mul_eq_mul_div]
    exact h
  have hD : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (m+1), 0 < j →
      ∀ a ∈ centers, HasWindowFactorialDensityAt (μ n a) σ j (r n a j) := by
    apply (Finset.range (m+1)).eventually_all.mpr
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Eventually.of_forall fun _ hj ↦ (Nat.lt_irrefl 0 hj).elim
    · exact (hR j hj).mono fun _ hn _ ↦ hn
  filter_upwards [hEach,hD] with n hn hDn a ha f hf hf₀
  have hSum : (∑ j ∈ Finset.range (m+1), factorialThinningDefect σ (r n a)
        (fun _ ↦ ginibreFactorialDensity) j) ≤ ε/2 := by
    calc
      _ ≤ ∑ _ ∈ Finset.range (m+1), eta := Finset.sum_le_sum fun j hj ↦ hn j hj a ha
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        dsimp [eta]
        push_cast
        field_simp
  have hReference : 2^m * (∫ x, ginibreFactorialDensity x ∂windowTupleMeasure σ m) / m.factorial < ε/2 := by
    rw [mul_pow] at htail
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (integral_ginibreFactorialDensity_le σ m) (by positivity))
      (by positivity)).trans_lt htail
  have h := abs_integral_configuration_sub_le_factorialThinning
    (fun j hj hjm ↦ hDn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)) hj a ha)
    (fun j hj _ ↦ hG j hj) hm hf hf₀
  linarith only [h,hSum,hReference]

theorem eventually_uniform_ginibreWindowVariation_of_factorialDensities
    {A : Type*} {centers : Set A}
    (σ : Measure ℂ) [IsFiniteMeasure σ]
    (μ : ℕ → A → Measure WindowConfigurationState) [∀ n a, IsProbabilityMeasure (μ n a)]
    (ν : Measure WindowConfigurationState) [IsProbabilityMeasure ν]
    (r : ℕ → A → (j : ℕ) → (Fin j → ℂ) → ℝ)
    (hR : ∀ j : ℕ, 0 < j → ∀ᶠ n in atTop, ∀ a ∈ centers,
      HasWindowFactorialDensityAt (μ n a) σ j (r n a j))
    (hG : HasWindowFactorialDensities ν σ (fun _ ↦ ginibreFactorialDensity))
    (hL1 : ∀ j : ℕ, 0 < j → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ a ∈ centers,
        (∫ x, |r n a j x - ginibreFactorialDensity x| ∂windowTupleMeasure σ j) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ centers, ∀ E : Set PlanarVagueMeasure, MeasurableSet E →
      |((μ n a).map FinitePlanarPoisson.configuration).real E -
        (ν.map FinitePlanarPoisson.configuration).real E| < ε := by
  filter_upwards [eventually_uniform_ginibreWindowTests_of_factorialDensities σ μ ν r hR hG hL1 hε]
    with n hn a ha E hE
  let f := E.indicator (fun _ : PlanarVagueMeasure ↦ (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hE
  have hf₀ (p : PlanarVagueMeasure) : 0 ≤ f p ∧ f p ≤ 1 := by
    by_cases hp : p ∈ E <;> simp [f,hp]
  rw [← integral_indicator_one hE,← integral_indicator_one hE]
  change |(∫ x, f x ∂(μ n a).map FinitePlanarPoisson.configuration) -
    (∫ x, f x ∂ν.map FinitePlanarPoisson.configuration)| < ε
  have hC := FinitePlanarPoisson.continuous_configuration.measurable
  rw [integral_map hC.aemeasurable hf.aestronglyMeasurable,
    integral_map hC.aemeasurable hf.aestronglyMeasurable]
  exact hn a ha f hf hf₀

end NHBandPoisson
