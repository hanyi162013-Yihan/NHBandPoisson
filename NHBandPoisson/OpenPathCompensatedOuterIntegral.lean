module

public import NHBandPoisson.OpenPathCompensatedOuterBound
public import NHBandPoisson.OpenPathCompensatedGaussianLimit

/-! Uniform exponential bounds for the integrated exterior envelope
relative to the Gaussian partition function. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

private theorem integral_exp_neg_abs_sum_eq (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ x : Fin k → ℝ, Real.exp (-(a * ∑ i, |x i|))) =
      ((∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(a * |t|)))).toReal) ^ k := by
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-(a * |t|)))
  let g (x : Fin k → ℝ) := Real.exp (-(a * ∑ i, |x i|))
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hI : Integrable g :=
    (integrable_toReal_of_lintegral_ne_top hg.ennreal_ofReal.aemeasurable
      (lintegral_exp_neg_abs_sum_ne_top k ha)).congr
      (ae_of_all _ fun _ ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le)
  have he (x : Fin k → ℝ) : ENNReal.ofReal (g x) = ∏ i, f (x i) := by
    unfold g
    rw [← neg_mul, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
    simp only [f, neg_mul]
  calc
    _ = (∫⁻ x, ENNReal.ofReal (g x)).toReal := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).symm
    _ = _ := by
      simp_rw [he, lintegral_pi_prod (fun _ : Fin k ↦ f) (fun _ ↦ hf)]
      rw [ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem exp_le_integral_openPathFlatGaussianWeight {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    Real.exp (-(3 / 2) * ((n + 1 : ℕ) : ℝ)) ≤
      ∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x := by
  let A := openPathIncrementCube n 1
  let g := openPathFlatGaussianWeight (n := n) q
  let b := Real.exp (-(3 / 2) * ((n + 1 : ℕ) : ℝ))
  have hA : MeasurableSet A := measurableSet_openPathIncrementCube n 1
  have hA₀ : volume A ≠ ∞ := (isCompact_Icc.measure_lt_top).ne
  have hV : (volume : Measure (Fin (n + 1) → ℝ)).real A = (2 : ℝ) ^ (n + 1) := by
    unfold A openPathIncrementCube Measure.real
    rw [Real.volume_Icc_pi_toReal (by intro i; norm_num)]
    simp only [sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hx (x : Fin (n + 1) → ℝ) (hxA : x ∈ A) : b ≤ g x := by
    have hx' := mem_openPathIncrementCube.mp hxA
    have hS : (∑ i, x i ^ 2) ≤ ((n + 1 : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ _ : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (x i)]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hx' i) 2).trans_eq (one_pow 2)
        _ = _ := by simp
    have hG := openPathBoundaryInterpolatedPrecision_quadratic_le hq hq'.le
      (s := 1) (t := 1) zero_le_one le_rfl zero_le_one le_rfl n x
    rw [openPathBoundaryInterpolatedPrecision_one] at hG
    apply Real.exp_le_exp.mpr
    change -(3 / 2) * ((n + 1 : ℕ) : ℝ) ≤ -(x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) / 2
    linarith only [hS, hG]
  have hg := integrable_openPathFlatGaussianWeight hq hq' n
  calc
    b ≤ (volume : Measure (Fin (n + 1) → ℝ)).real A * b := by
      rw [hV]
      exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by norm_num))
    _ = ∫ _ in A, b := (setIntegral_const b).symm
    _ ≤ ∫ x in A, g x := setIntegral_mono_on (integrableOn_const hA₀) hg.integrableOn hA hx
    _ ≤ _ := setIntegral_le_integral hg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)

theorem exists_integral_openPathOuterLaplaceEnvelope_div_le {q : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3) :
    ∃ K ≥ (0 : ℝ), ∀ (n : ℕ) (R : ℝ),
      Integrable (openPathOuterLaplaceEnvelope (n := n) (openPathCoercivityConstant q) R) ∧
      (∫ x : Fin (n + 1) → ℝ, openPathOuterLaplaceEnvelope (openPathCoercivityConstant q) R x) /
        (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x) ≤
        Real.exp (K * ((n + 1 : ℕ) : ℝ) - (openPathCoercivityConstant q / 2) * R ^ 2) := by
  let C := openPathCoercivityConstant q
  let a := C / 4
  let J := 1 + (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(a * |t|)))).toReal
  let K := C / 8 + 3 / 2 + Real.log J
  have hq₁ : q < 1 := by linarith only [hq']
  have hC : 0 < C := openPathCoercivityConstant_pos hq'
  have ha : 0 < a := by positivity
  have hJ₁ : 1 ≤ J := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hJ : 0 < J := zero_lt_one.trans_le hJ₁
  have hK : 0 ≤ K := by unfold K; positivity [Real.log_nonneg hJ₁]
  refine ⟨K, hK, ?_⟩
  intro n R
  let M : ℝ := (n + 1 : ℕ)
  let H (x : Fin (n + 1) → ℝ) := Real.exp (-(a * ∑ i, |x i|))
  let b := Real.exp (-(C / 2) * R ^ 2 + C * M / 8)
  have hh : Measurable H := by unfold H; fun_prop
  have hI : Integrable H :=
    (integrable_toReal_of_lintegral_ne_top hh.ennreal_ofReal.aemeasurable
      (lintegral_exp_neg_abs_sum_ne_top (n + 1) ha)).congr
      (ae_of_all _ fun _ ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le)
  refine ⟨hI.const_mul b, ?_⟩
  let Z := ∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x
  have hZ : Real.exp (-(3 / 2) * M) ≤ Z := exp_le_integral_openPathFlatGaussianWeight hq hq₁ n
  have hInt : (∫ x, H x) ≤ J ^ (n + 1) := by
    unfold H
    rw [integral_exp_neg_abs_sum_eq _ ha]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (le_add_of_nonneg_left zero_le_one) _
  have hExp : J ^ (n + 1) = Real.exp (Real.log J * M) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hJ]
  have hN : 0 ≤ ∫ x, b * H x := integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  change (∫ x, b * H x) / Z ≤ Real.exp (K * M - (C / 2) * R ^ 2)
  calc
    _ ≤ (∫ x, b * H x) / Real.exp (-(3 / 2) * M) :=
      div_le_div_of_nonneg_left hN (Real.exp_pos _) hZ
    _ ≤ b * J ^ (n + 1) / Real.exp (-(3 / 2) * M) := by
      rw [integral_const_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInt (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by
      rw [hExp]
      unfold b K
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring

end NHBandPoisson
