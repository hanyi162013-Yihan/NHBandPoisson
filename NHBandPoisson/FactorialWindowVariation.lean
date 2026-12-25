module

public import NHBandPoisson.WindowFactorialDensities

/-! Lemma 12.4 of arXiv:2612.04018 for finite window configurations:
total variation is controlled by finitely many factorial density
defects and the reference factorial moment at the last order. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson

def factorialThinningDefect (σ : Measure ℂ) (r s : (j : ℕ) → (Fin j → ℂ) → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else
    2^(j-1) * (∫ x, |r j x - s j x| ∂windowTupleMeasure σ j) / j.factorial

theorem abs_integral_configuration_sub_truncation_le
    {μ : Measure WindowConfigurationState} [IsProbabilityMeasure μ]
    {σ : Measure ℂ} {r : (j : ℕ) → (Fin j → ℂ) → ℝ} {m : ℕ}
    (h : ∀ j, 0 < j → j ≤ m → HasWindowFactorialDensityAt μ σ j (r j))
    (hm : 0 < m) {f : PlanarVagueMeasure → ℝ} (hf : Measurable f)
    (hf₀ : ∀ p, 0 ≤ f p ∧ f p ≤ 1) :
    |(∫ p, f (FinitePlanarPoisson.configuration p) ∂μ) -
      ∑ j ∈ Finset.range m, ∫ p, thinningCoefficient (f ∘ listConfiguration) j (windowStatePoints p) ∂μ| ≤
    2^(m-1) * (∫ x, r m x ∂windowTupleMeasure σ m) / m.factorial := by
  let F (p : WindowConfigurationState) := f (FinitePlanarPoisson.configuration p)
  let A (j : ℕ) (p : WindowConfigurationState) :=
    thinningCoefficient (f ∘ listConfiguration) j (windowStatePoints p)
  have hF : Integrable F μ := Integrable.of_bound
    (hf.comp FinitePlanarPoisson.continuous_configuration.measurable).aestronglyMeasurable 1
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (hf₀ _).1]
      exact (hf₀ _).2)
  have hA (j : ℕ) (hjm : j ≤ m) : Integrable (A j) μ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [A,thinningCoefficient_zero]
    · exact ((h j hj hjm).integral_thinningCoefficient hj hf hf₀).1
  have hD (p : WindowConfigurationState) :
      |F p - ∑ j ∈ Finset.range m, A j p| ≤ 2^(m-1) * (p.1.choose m : ℝ) := by
    have hD := abs_thinningTruncation_error_le_of_unitInterval
      (f := f ∘ listConfiguration) (fun p ↦ hf₀ (listConfiguration p)) m hm (windowStatePoints p)
    rw [show (f ∘ listConfiguration) (windowStatePoints p) = F p by
        exact congrArg f (listConfiguration_windowStatePoints p),
      show (windowStatePoints p).length = p.1 by simp [windowStatePoints]] at hD
    exact hD
  obtain ⟨hChoose,hMoment⟩ := (h m hm le_rfl).integral_choose
  rw [← integral_finsetSum _ (fun j hj ↦ hA j ((Finset.mem_range.mp hj).le)), ← integral_sub hF (integrable_finsetSum _ fun j hj ↦ hA j ((Finset.mem_range.mp hj).le))]
  calc
    _ ≤ ∫ p, |F p - ∑ j ∈ Finset.range m, A j p| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ p, 2^(m-1) * (p.1.choose m : ℝ) ∂μ :=
      integral_mono ((hF.sub (integrable_finsetSum _ fun j hj ↦ hA j ((Finset.mem_range.mp hj).le))).abs) (hChoose.const_mul _) hD
    _ = _ := by rw [integral_const_mul,hMoment,mul_div_assoc]

private theorem abs_integral_thinningCoefficient_sub_le
    {μ ν : Measure WindowConfigurationState} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {σ : Measure ℂ} {r s : (j : ℕ) → (Fin j → ℂ) → ℝ}
    {m : ℕ}
    (hR : ∀ j, 0 < j → j ≤ m → HasWindowFactorialDensityAt μ σ j (r j))
    (hS : ∀ j, 0 < j → j ≤ m → HasWindowFactorialDensityAt ν σ j (s j))
    {f : PlanarVagueMeasure → ℝ} (hf : Measurable f) (hf₀ : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    (j : ℕ) (hjm : j ≤ m) :
    |(∫ p, thinningCoefficient (f ∘ listConfiguration) j (windowStatePoints p) ∂μ) -
      (∫ p, thinningCoefficient (f ∘ listConfiguration) j (windowStatePoints p) ∂ν)| ≤
        factorialThinningDefect σ r s j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [factorialThinningDefect]
  let a (x : Fin j → ℂ) := configurationDifference (f ∘ listConfiguration) (List.ofFn x) []
  let ψ := windowTupleMeasure σ j
  have ha : Measurable a := measurable_configurationDifference_ofFn hf
  have haB (x : Fin j → ℂ) : |a x| ≤ 2^(j-1) := by
    have hNot : List.ofFn x ≠ [] := fun h ↦ hj.ne' (by simpa using congrArg List.length h)
    have h := abs_configurationDifference_le_of_unitInterval (f := f ∘ listConfiguration)
      (fun p ↦ hf₀ (listConfiguration p)) (List.ofFn x) [] hNot
    simpa only [a,List.length_ofFn] using h
  have hInt (v : (Fin j → ℂ) → ℝ) (hv : Integrable v ψ) : Integrable (fun x ↦ a x * v x) ψ :=
    hv.bdd_mul ha.aestronglyMeasurable (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using haB x)
  have hr := (hR j hj hjm).integrable_density
  have hs := (hS j hj hjm).integrable_density
  rw [((hR j hj hjm).integral_thinningCoefficient hj hf hf₀).2,((hS j hj hjm).integral_thinningCoefficient hj hf hf₀).2,
    factorialThinningDefect,ite_eq_right hj.ne',← sub_div,abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (j.factorial : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← integral_sub (hInt _ hr) (hInt _ hs)]
  change |∫ x, a x * r j x - a x * s j x ∂ψ| ≤ _
  simp_rw [← mul_sub]
  calc
    _ ≤ ∫ x, |a x * (r j x - s j x)| ∂ψ := abs_integral_le_integral_abs
    _ ≤ ∫ x, 2^(j-1) * |r j x - s j x| ∂ψ :=
      integral_mono (hInt _ (hr.sub hs)).abs ((hr.sub hs).abs.const_mul _) fun x ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (haB x) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

theorem abs_integral_configuration_sub_le_factorialThinning
    {μ ν : Measure WindowConfigurationState} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {σ : Measure ℂ} {r s : (j : ℕ) → (Fin j → ℂ) → ℝ}
    {m : ℕ}
    (hR : ∀ j, 0 < j → j ≤ m → HasWindowFactorialDensityAt μ σ j (r j))
    (hS : ∀ j, 0 < j → j ≤ m → HasWindowFactorialDensityAt ν σ j (s j))
    (hm : 0 < m) {f : PlanarVagueMeasure → ℝ} (hf : Measurable f)
    (hf₀ : ∀ p, 0 ≤ f p ∧ f p ≤ 1) :
    |(∫ p, f (FinitePlanarPoisson.configuration p) ∂μ) -
      (∫ p, f (FinitePlanarPoisson.configuration p) ∂ν)| ≤
        (∑ j ∈ Finset.range (m+1), factorialThinningDefect σ r s j) +
          2^m * (∫ x, s m x ∂windowTupleMeasure σ m) / m.factorial := by
  let R := ∫ p, f (FinitePlanarPoisson.configuration p) ∂μ
  let S := ∫ p, f (FinitePlanarPoisson.configuration p) ∂ν
  let A (ρ : Measure WindowConfigurationState) (j : ℕ) :=
    ∫ p, thinningCoefficient (f ∘ listConfiguration) j (windowStatePoints p) ∂ρ
  let A₁ := ∑ j ∈ Finset.range m, A μ j
  let A₂ := ∑ j ∈ Finset.range m, A ν j
  let ψ := windowTupleMeasure σ m
  have hA₁ : |R-A₁| ≤ 2^(m-1) * (∫ x, r m x ∂ψ) / m.factorial :=
    abs_integral_configuration_sub_truncation_le hR hm hf hf₀
  have hA₂ : |S-A₂| ≤ 2^(m-1) * (∫ x, s m x ∂ψ) / m.factorial :=
    abs_integral_configuration_sub_truncation_le hS hm hf hf₀
  have hAB : |A₁-A₂| ≤ ∑ j ∈ Finset.range m, factorialThinningDefect σ r s j := by
    change |(∑ j ∈ Finset.range m, A μ j) - ∑ j ∈ Finset.range m, A ν j| ≤ _
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦
      abs_integral_thinningCoefficient_sub_le hR hS hf hf₀ j (Finset.mem_range.mp hj).le)
  have hInt : (∫ x, r m x ∂ψ) ≤ (∫ x, |r m x-s m x| ∂ψ) + (∫ x, s m x ∂ψ) := by
    have hr : Integrable (r m) ψ := (hR m hm le_rfl).integrable_density
    have hs : Integrable (s m) ψ := (hS m hm le_rfl).integrable_density
    have hd : Integrable (fun x ↦ |r m x-s m x|) ψ := (hr.sub hs).abs
    rw [← integral_add hd hs]
    exact integral_mono hr (hd.add hs) fun x ↦ by linarith [le_abs_self (r m x - s m x)]
  have hRBound : 2^(m-1) * (∫ x, r m x ∂ψ) / m.factorial ≤
      factorialThinningDefect σ r s m + 2^(m-1) * (∫ x, s m x ∂ψ) / m.factorial := by
    rw [factorialThinningDefect,ite_eq_right hm.ne',← add_div,← mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInt (by positivity)) (by positivity)
  change |R-S| ≤ _
  rw [show R-S = (R-A₁)+(A₁-A₂)+(A₂-S) by ring,Finset.sum_range_succ]
  have hSum := (abs_add_le ((R-A₁)+(A₁-A₂)) (A₂-S)).trans
    (add_le_add (abs_add_le (R-A₁) (A₁-A₂)) (le_refl |A₂-S|))
  rw [abs_sub_comm A₂ S] at hSum
  apply hSum.trans
  apply (add_le_add (add_le_add (hA₁.trans hRBound) hAB) hA₂).trans_eq
  have hPow : (2:ℝ)^m = 2^(m-1)*2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp [pow_succ]
  rw [hPow]
  ring

theorem abs_windowConfigurationProbability_sub_le_factorialThinning
    {μ ν : Measure WindowConfigurationState} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {σ : Measure ℂ} {r s : (j : ℕ) → (Fin j → ℂ) → ℝ}
    {m : ℕ}
    (hR : ∀ j, 0 < j → j ≤ m → HasWindowFactorialDensityAt μ σ j (r j))
    (hS : ∀ j, 0 < j → j ≤ m → HasWindowFactorialDensityAt ν σ j (s j))
    (hm : 0 < m) {E : Set PlanarVagueMeasure} (hE : MeasurableSet E) :
    |(μ.map FinitePlanarPoisson.configuration).real E - (ν.map FinitePlanarPoisson.configuration).real E| ≤
        (∑ j ∈ Finset.range (m+1), factorialThinningDefect σ r s j) +
          2^m * (∫ x, s m x ∂windowTupleMeasure σ m) / m.factorial := by
  let f := E.indicator (fun _ : PlanarVagueMeasure ↦ (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hE
  have hf₀ (p : PlanarVagueMeasure) : 0 ≤ f p ∧ f p ≤ 1 := by
    by_cases hp : p ∈ E <;> simp [f,hp]
  have hConfig := FinitePlanarPoisson.continuous_configuration.measurable
  rw [← integral_indicator_one hE,← integral_indicator_one hE]
  change |(∫ x, f x ∂μ.map FinitePlanarPoisson.configuration) -
    (∫ x, f x ∂ν.map FinitePlanarPoisson.configuration)| ≤ _
  rw [integral_map hConfig.aemeasurable hf.aestronglyMeasurable,
    integral_map hConfig.aemeasurable hf.aestronglyMeasurable]
  exact abs_integral_configuration_sub_le_factorialThinning hR hS hm hf hf₀

end NHBandPoisson
