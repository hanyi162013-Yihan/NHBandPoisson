module

public import NHBandPoisson.OpenPathGaussianQuadraticEnvelope
public import NHBandPoisson.OpenPathClippedCubicWeightedComparison

/-! Bounded Gaussian moments absorb a quadratic log-density perturbation
whose size times the number of coordinates tends to zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace NHBandPoisson

theorem abs_exp_sub_one_le_exp_sub_one_of_abs_le {x A : ℝ} (h : |x| ≤ A) :
    |Real.exp x - 1| ≤ Real.exp A - 1 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
    exact sub_le_sub_right (Real.exp_le_exp.mpr ((le_abs_self _).trans h)) _
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx))]
    have hExp := Real.exp_le_exp.mpr ((neg_le_abs x).trans h)
    linarith only [hExp, Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

theorem openPathFlatGaussian_weight_quadraticEnvelope
    {q c A J : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (m : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hδL : Tendsto δ atTop (𝓝 0))
    (hδM : Tendsto (fun n ↦ δ n * ((m n + 1 : ℕ) : ℝ)) atTop (𝓝 0))
    (ψ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ)
    (hψ : ∀ n, Measurable (ψ n)) (hψ₀ : ∀ n x, 0 ≤ ψ n x)
    (hψ₂ : ∀ᶠ n in atTop, Integrable (fun x ↦ ψ n x ^ 2)
      ((openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)) ∧
      (∫ x, ψ n x ^ 2 ∂((openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp))) ≤ J)
    (hψ₄ : ∀ᶠ n in atTop, Integrable (fun x ↦ ψ n x ^ 4)
      ((openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)) ∧
      (∫ x, ψ n x ^ 4 ∂((openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp))) ≤ J) :
    let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)
    let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.exp (δ n * (c + A * ∑ i, x i ^ 2))
    (∀ᶠ n in atTop, Integrable (fun x ↦ (ψ n x * F n x) ^ 2) (μ n) ∧
      (∫ x, (ψ n x * F n x) ^ 2 ∂μ n) ≤ Real.sqrt J * Real.sqrt 2) ∧
    (∀ᶠ n in atTop, Integrable (fun x ↦ ψ n x * (F n x - 1)) (μ n)) ∧
    Tendsto (fun n ↦ ∫ x, ψ n x * (F n x - 1) ∂μ n) atTop (𝓝 0) := by
  intro μ F
  have hF (n : ℕ) : Measurable (F n) := by unfold F; fun_prop
  have hF₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 1 ≤ F n x := by
    unfold F
    exact Real.one_le_exp (by positivity [hδ n])
  have hPower (p : ℕ) :
      (∀ᶠ n in atTop, Integrable (fun x ↦ F n x ^ p) (μ n)) ∧
      Tendsto (fun n ↦ ∫ x, F n x ^ p ∂μ n) atTop (𝓝 1) := by
    let δ' (n : ℕ) := (p : ℝ) * δ n
    have hδ' (n : ℕ) : 0 ≤ δ' n := mul_nonneg (Nat.cast_nonneg _) (hδ n)
    have hδL' : Tendsto δ' atTop (𝓝 0) := by simpa only [mul_zero] using hδL.const_mul (p : ℝ)
    have hδM' : Tendsto (fun n ↦ δ' n * ((m n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero, δ', mul_assoc] using hδM.const_mul (p : ℝ)
    have h := tendsto_openPathFlatGaussian_exp_quadraticEnvelope hq hq' hc hA m δ' hδ' hδL' hδM'
    have he (n : ℕ) (x : Fin (m n + 1) → ℝ) :
        Real.exp (δ' n * (c + A * ∑ i, x i ^ 2)) = F n x ^ p := by
      unfold δ' F
      rw [mul_assoc, Real.exp_nat_mul]
    simp_rw [he] at h
    exact h
  have h₂ := hPower 2
  have h₄ := hPower 4
  have hSq₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) :
      (F n x - 1) ^ 2 ≤ F n x ^ 2 - 1 := by nlinarith only [hF₀ n x]
  have hErrInt : ∀ᶠ n in atTop, Integrable (fun x ↦ (F n x - 1) ^ 2) (μ n) ∧
      (∫ x, (F n x - 1) ^ 2 ∂μ n) ≤ (∫ x, F n x ^ 2 ∂μ n) - 1 := by
    filter_upwards [h₂.1] with n hn
    let N := openPathFlatQuadraticIncrementLaw q 1 (m n)
    let _ : IsProbabilityMeasure N := by unfold N openPathFlatQuadraticIncrementLaw; infer_instance
    let _ : IsProbabilityMeasure (μ n) :=
      (Measure.isProbabilityMeasure_map_iff (MeasurableEquiv.toLp 2 (Fin (m n + 1) → ℝ)).symm.measurable.aemeasurable).mpr
        (show IsProbabilityMeasure N from inferInstance)
    have hD : Integrable (fun x ↦ F n x ^ 2 - 1) (μ n) := hn.sub (integrable_const (1 : ℝ))
    have hI : Integrable (fun x ↦ (F n x - 1) ^ 2) (μ n) :=
      hD.mono' (((hF n).sub_const 1).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg (F n x - 1))]
          exact hSq₀ n x)
    refine ⟨hI, ?_⟩
    have h := integral_mono hI hD (hSq₀ n)
    rw [integral_sub hn (integrable_const _), integral_const] at h
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using h
  have hErrLP : ∀ᶠ n in atTop, MemLp (fun x ↦ F n x - 1) 2 (μ n) :=
    hErrInt.mono fun n hn ↦ (memLp_two_iff_integrable_sq ((hF n).sub_const _).aestronglyMeasurable).mpr hn.1
  have hψLP : ∀ᶠ n in atTop, MemLp (ψ n) 2 (μ n) :=
    hψ₂.mono fun n hn ↦ (memLp_two_iff_integrable_sq (hψ n).aestronglyMeasurable).mpr hn.1
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hψ₄, h₄.1, h₄.2.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn hFn hBd
    have hF2 : Integrable (fun x ↦ (F n x ^ 2) ^ 2) (μ n) := by simpa only [← pow_mul] using hFn
    have hψ2 : Integrable (fun x ↦ (ψ n x ^ 2) ^ 2) (μ n) := by simpa only [← pow_mul] using hn.1
    have hF2L := (memLp_two_iff_integrable_sq ((hF n).pow_const 2).aestronglyMeasurable).mpr hF2
    have hψ2L := (memLp_two_iff_integrable_sq ((hψ n).pow_const 2).aestronglyMeasurable).mpr hψ2
    refine ⟨?_, ?_⟩
    · simp only [mul_pow]
      exact hψ2L.integrable_mul hF2L
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all (μ n) fun x ↦ sq_nonneg (ψ n x)) (ae_of_all (μ n) fun x ↦ sq_nonneg (F n x))
      (show MemLp (fun x ↦ ψ n x ^ 2) (ENNReal.ofReal 2) (μ n) from by simpa using hψ2L)
      (show MemLp (fun x ↦ F n x ^ 2) (ENNReal.ofReal 2) (μ n) from by simpa using hF2L)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, ← pow_mul] at h
    simp only [mul_pow]
    exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hn.2) (Real.sqrt_le_sqrt hBd.le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · filter_upwards [hψLP, hErrLP] with n hψn hFn
    exact hψn.integrable_mul hFn
  · have h := h₂.2.sub_const 1
    rw [sub_self] at h
    have h' := ((Real.continuous_sqrt.tendsto 0).comp h).const_mul (Real.sqrt J)
    simp only [Real.sqrt_zero, mul_zero, Function.comp_def] at h'
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      integral_nonneg fun x ↦ mul_nonneg (hψ₀ n x) (sub_nonneg.mpr (hF₀ n x))) ?_ h'
    filter_upwards [hψ₂, hψLP, hErrLP, hErrInt] with n hψn hψL hFL hEn
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all (μ n) (hψ₀ n)) (ae_of_all (μ n) fun x ↦ sub_nonneg.mpr (hF₀ n x))
      (show MemLp (ψ n) (ENNReal.ofReal 2) (μ n) from by simpa using hψL)
      (show MemLp (fun x ↦ F n x - 1) (ENNReal.ofReal 2) (μ n) from by simpa using hFL)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
    exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hψn.2) (Real.sqrt_le_sqrt hEn.2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end NHBandPoisson
