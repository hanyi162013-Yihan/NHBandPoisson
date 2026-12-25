module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

/-! The fourth moment of a sum of centered independent variables
has only the two pure moments and the product of their variances. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_pow_of_memLp_four {X : Ω → ℝ} (hX : MemLp X 4 μ) {j : ℕ} (hj : j ≤ 4) :
    Integrable (fun ω ↦ (X ω)^j) μ := by
  have h : MemLp X (j:ℝ≥0∞) μ := hX.mono_exponent (by exact_mod_cast hj)
  refine h.integrable_norm_pow'.mono' ((hX.aemeasurable.pow_const _).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [norm_pow]

theorem integral_four_add_of_indepFun_zero_mean {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hI : IndepFun X Y μ)
    (hX₄ : MemLp X 4 μ) (hY₄ : MemLp Y 4 μ)
    (hX₀ : (∫ ω, X ω ∂μ) = 0) (hY₀ : (∫ ω, Y ω ∂μ) = 0) :
    (∫ ω, (X ω+Y ω)^4 ∂μ) = (∫ ω, (X ω)^4 ∂μ) +
      6*(∫ ω, (X ω)^2 ∂μ)*(∫ ω, (Y ω)^2 ∂μ) + (∫ ω, (Y ω)^4 ∂μ) := by
  have hInd (i j : ℕ) : IndepFun (fun ω ↦ (X ω)^i) (fun ω ↦ (Y ω)^j) μ :=
    hI.comp (measurable_id.pow_const i) (measurable_id.pow_const j)
  have hProd (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) :
      Integrable (fun ω ↦ (X ω)^i*(Y ω)^j) μ :=
    (hInd i j).integrable_mul (integrable_pow_of_memLp_four hX₄ hi) (integrable_pow_of_memLp_four hY₄ hj)
  have hM (i j : ℕ) : (∫ ω, (X ω)^i*(Y ω)^j ∂μ) =
      (∫ ω, (X ω)^i ∂μ)*(∫ ω, (Y ω)^j ∂μ) :=
    (hInd i j).integral_fun_mul_eq_mul_integral (hX.pow_const i).aestronglyMeasurable (hY.pow_const j).aestronglyMeasurable
  have hL₁ : Integrable (fun ω ↦ 4*((X ω)^3*(Y ω)^1)) μ :=
    (hProd 3 1 (by decide) (by decide)).const_mul 4
  have hL₂ : Integrable (fun ω ↦ 6*((X ω)^2*(Y ω)^2)) μ :=
    (hProd 2 2 (by decide) (by decide)).const_mul 6
  have hL₃ : Integrable (fun ω ↦ 4*((X ω)^1*(Y ω)^3)) μ :=
    (hProd 1 3 (by decide) (by decide)).const_mul 4
  have hL₄ := integrable_pow_of_memLp_four hX₄ (le_refl 4)
  have hL₅ := integrable_pow_of_memLp_four hY₄ (le_refl 4)
  have he (ω : Ω) : (X ω+Y ω)^4 = (X ω)^4 + 4*((X ω)^3*(Y ω)^1) +
      6*((X ω)^2*(Y ω)^2) + 4*((X ω)^1*(Y ω)^3) + (Y ω)^4 := by ring
  simp_rw [he]
  have h₁ := integral_add (((hL₄.add hL₁).add hL₂).add hL₃) hL₅
  have h₂ := integral_add ((hL₄.add hL₁).add hL₂) hL₃
  have h₃ := integral_add (hL₄.add hL₁) hL₂
  have h₄ := integral_add hL₄ hL₁
  simp only [Pi.add_apply] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  simp_rw [integral_const_mul, hM, pow_one, hX₀, hY₀]
  ring

theorem memLp_four_and_moments_sum_centered_independent
    {X : ℕ → Ω → ℝ} (hInd : iIndepFun X μ)
    (hX : ∀ i, Measurable (X i)) (hX₄ : ∀ i, MemLp (X i) 4 μ)
    (hX₀ : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    {v : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hX₂ : ∀ i, (∫ ω, (X i ω)^2 ∂μ) = 2*v i)
    {K : ℝ} (hK : 12 ≤ K) (hXK : ∀ i, (∫ ω, (X i ω)^4 ∂μ) ≤ K*(v i)^2)
    (M : ℕ) :
    let Y (ω : Ω) := ∑ i ∈ Finset.range M, X i ω
    let V := ∑ i ∈ Finset.range M, v i
    MemLp Y 4 μ ∧ (∫ ω, Y ω ∂μ) = 0 ∧ (∫ ω, (Y ω)^2 ∂μ) = 2*V ∧
      (∫ ω, (Y ω)^4 ∂μ) ≤ K*V^2 := by
  induction M with
  | zero => simp [memLp_const]
  | succ M ih =>
    let Y (ω : Ω) := ∑ i ∈ Finset.range M, X i ω
    let V := ∑ i ∈ Finset.range M, v i
    obtain ⟨hY₄,hY₀,hY₂,hY4⟩ := ih
    change (∫ ω, Y ω ∂μ) = 0 at hY₀
    change (∫ ω, (Y ω)^2 ∂μ) = 2*V at hY₂
    change (∫ ω, (Y ω)^4 ∂μ) ≤ K*V^2 at hY4
    have hY : Measurable Y := Finset.measurable_fun_sum _ fun i _ ↦ hX i
    have hIndY : IndepFun Y (X M) μ := by
      have h := hInd.indepFun_finsetSum_of_notMem hX
        (show M ∉ Finset.range M by simp)
      have he : Y = ∑ i ∈ Finset.range M, X i := by
        funext ω
        simp only [Y, Finset.sum_apply]
      rw [he]
      exact h
    have hV : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ hv i
    simp only [Finset.sum_range_succ]
    change MemLp (fun ω ↦ Y ω+X M ω) 4 μ ∧ (∫ ω, Y ω+X M ω ∂μ) = 0 ∧
      (∫ ω, (Y ω+X M ω)^2 ∂μ) = 2*(V+v M) ∧
      (∫ ω, (Y ω+X M ω)^4 ∂μ) ≤ K*(V+v M)^2
    have hAdd₄ : MemLp (fun ω ↦ Y ω+X M ω) 4 μ := hY₄.add (hX₄ M)
    have hAdd₀ : (∫ ω, Y ω+X M ω ∂μ) = 0 := by
      rw [integral_add (hY₄.integrable (by norm_num)) ((hX₄ M).integrable (by norm_num)),
        hY₀,hX₀ M,add_zero]
    refine ⟨hAdd₄,hAdd₀,?_,?_⟩
    · have hV₁ := hIndY.variance_fun_add
        (hY₄.mono_exponent (by norm_num : (2:ℝ≥0∞)≤4))
        ((hX₄ M).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4))
      change variance (Y+X M) μ = variance Y μ + variance (X M) μ at hV₁
      rw [variance_eq_integral (hY.add (hX M)).aemeasurable,
        variance_eq_integral hY.aemeasurable, variance_eq_integral (hX M).aemeasurable] at hV₁
      simp only [Pi.add_apply, hAdd₀, hY₀, hX₀ M, sub_zero, hY₂, hX₂ M] at hV₁
      simpa only [mul_add] using hV₁
    · rw [integral_four_add_of_indepFun_zero_mean hY (hX M) hIndY hY₄ (hX₄ M) hY₀ (hX₀ M),
        hY₂, hX₂ M]
      have he : 0 ≤ (K-12)*(V*v M) := mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg hV (hv M))
      nlinarith [hY4,hXK M]

theorem integral_cube_add_of_indepFun_zero_mean {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hI : IndepFun X Y μ)
    (hX₄ : MemLp X 4 μ) (hY₄ : MemLp Y 4 μ)
    (hX₀ : (∫ ω, X ω ∂μ) = 0) (hY₀ : (∫ ω, Y ω ∂μ) = 0) :
    (∫ ω, (X ω+Y ω)^3 ∂μ) = (∫ ω, (X ω)^3 ∂μ)+(∫ ω, (Y ω)^3 ∂μ) := by
  have h₁ := hI.comp (measurable_id.pow_const 2) measurable_id
  have h₂ := hI.comp measurable_id (measurable_id.pow_const 2)
  have hI₁ : Integrable (fun ω ↦ (X ω)^2*Y ω) μ :=
    h₁.integrable_mul (integrable_pow_of_memLp_four hX₄ (by decide)) (hY₄.integrable (by norm_num))
  have hI₂ : Integrable (fun ω ↦ X ω*(Y ω)^2) μ :=
    h₂.integrable_mul (hX₄.integrable (by norm_num)) (integrable_pow_of_memLp_four hY₄ (by decide))
  have hM₁ : (∫ ω, (X ω)^2*Y ω ∂μ) = 0 := by
    have h := h₁.integral_fun_mul_eq_mul_integral (hX.pow_const 2).aestronglyMeasurable hY.aestronglyMeasurable
    simpa only [Function.comp_def,id_eq,hY₀,mul_zero] using h
  have hM₂ : (∫ ω, X ω*(Y ω)^2 ∂μ) = 0 := by
    have h := h₂.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable (hY.pow_const 2).aestronglyMeasurable
    simpa only [Function.comp_def,id_eq,hX₀,zero_mul] using h
  have h₁I : Integrable (fun ω ↦ 3*((X ω)^2*Y ω)) μ := hI₁.const_mul _
  have h₂I : Integrable (fun ω ↦ 3*(X ω*(Y ω)^2)) μ := hI₂.const_mul _
  have hX₃ := integrable_pow_of_memLp_four hX₄ (show 3≤4 by decide)
  have hY₃ := integrable_pow_of_memLp_four hY₄ (show 3≤4 by decide)
  have he (ω : Ω) : (X ω+Y ω)^3 =
      (X ω)^3+3*((X ω)^2*Y ω)+3*(X ω*(Y ω)^2)+(Y ω)^3 := by ring
  have hs₁ := integral_add ((hX₃.add h₁I).add h₂I) hY₃
  have hs₂ := integral_add (hX₃.add h₁I) h₂I
  have hs₃ := integral_add hX₃ h₁I
  simp only [Pi.add_apply] at hs₁ hs₂ hs₃
  simp_rw [he]
  rw [hs₁,hs₂,hs₃,integral_const_mul,integral_const_mul,hM₁,hM₂]
  ring

end NHBandPoisson
