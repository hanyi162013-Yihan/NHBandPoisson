module

public import NHBandPoisson.SquareMomentComparison
public import Mathlib.Algebra.Order.Chebyshev

/-! Comparing products of four variables requires only square mean
errors and an eighth-moment bound for the original variables. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

private theorem abs_finset_prod_sub_le {I : Type*} (s : Finset I) (x y : I → ℝ)
    {B : ℝ} (hB : 1 ≤ B) (hx : ∀ i ∈ s, |x i| ≤ B) (hy : ∀ i ∈ s, |y i| ≤ B) :
    |(∏ i ∈ s, x i)-(∏ i ∈ s, y i)| ≤ B^s.card*∑ i ∈ s, |x i-y i| := by
  classical
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hx' j (hj : j ∈ s) := hx j (Finset.mem_insert_of_mem hj)
    have hy' j (hj : j ∈ s) := hy j (Finset.mem_insert_of_mem hj)
    have hProd : |∏ j ∈ s, x j| ≤ B^s.card := by
      rw [Finset.abs_prod,← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hx'
    have hPow : B^s.card ≤ B^s.card*B := le_mul_of_one_le_right (pow_nonneg hB₀ _) hB
    have hEq : x i*(∏ j ∈ s, x j)-y i*(∏ j ∈ s, y j) =
        (x i-y i)*(∏ j ∈ s, x j)+y i*((∏ j ∈ s, x j)-(∏ j ∈ s, y j)) := by ring
    rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,hEq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,pow_succ]
    calc
      _ ≤ |x i-y i| * (B^s.card*B)+B*(B^s.card*(∑ j ∈ s, |x j-y j|)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hProd.trans hPow) (abs_nonneg _))
          (mul_le_mul (hy i (Finset.mem_insert_self i s)) (ih hx' hy') (abs_nonneg _)
            (zero_le_one.trans hB))
      _ = _ := by ring

set_option maxHeartbeats 5000000 in
theorem abs_integral_four_product_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Fin 4 → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hX₈ : ∀ i, Integrable (fun p ↦ |X i p|^8) μ)
    (hDiff : ∀ i, MemLp (X i-Y i) 2 μ) {K : ℝ} (hK : 0 ≤ K)
    (hYB : ∀ i, ∀ᵐ p ∂μ, |Y i p| ≤ K) :
    |(∫ p, ∏ i, X i p ∂μ)-(∫ p, ∏ i, Y i p ∂μ)| ≤
      (∑ i, Real.sqrt (∫ p, (X i p-Y i p)^2 ∂μ)) *
        Real.sqrt (5^7*((1+K)^8+∑ i, ∫ p, |X i p|^8 ∂μ)) := by
  let V (i : Option (Fin 4)) (p : Ω) := i.elim (1+K) (fun j ↦ |X j p|)
  let W (p : Ω) := ∑ i, V i p
  have hW (p : Ω) : W p = 1+K+∑ i, |X i p| := by
    simp [W,V,Fintype.sum_option]
  have hV₀ (i : Option (Fin 4)) (p : Ω) : 0 ≤ V i p := by
    cases i with
    | none => exact add_nonneg zero_le_one hK
    | some i => exact abs_nonneg _
  have hV₈ (i : Option (Fin 4)) : Integrable (fun p ↦ (V i p)^8) μ := by
    cases i with
    | none =>
      change Integrable (fun _ : Ω ↦ (1+K)^8) μ
      exact integrable_const _
    | some i => exact hX₈ i
  have hMeasV (i : Option (Fin 4)) : Measurable (V i) := by
    cases i with
    | none => exact measurable_const
    | some i => exact continuous_abs.measurable.comp (hX i)
  have hMeasW : Measurable W := Finset.measurable_fun_sum _ (fun i _ ↦ hMeasV i)
  have hW₁ (p : Ω) : 1 ≤ W p := by
    rw [hW]
    have h := Finset.sum_nonneg (s:=Finset.univ) (fun (i : Fin 4) _ ↦ abs_nonneg (X i p))
    linarith
  have hXW (p : Ω) (i : Fin 4) : |X i p| ≤ W p :=
    (Finset.single_le_sum (f:=fun j ↦ V j p) (fun j _ ↦ hV₀ j p) (Finset.mem_univ (some i)))
  have hWY (p : Ω) : K ≤ W p := by
    rw [hW]
    have h := Finset.sum_nonneg (s:=Finset.univ) (fun (i : Fin 4) _ ↦ abs_nonneg (X i p))
    linarith
  have hWpow (p : Ω) : (W p)^8 ≤ 5^7*∑ i, (V i p)^8 := by
    have h := pow_sum_le_card_mul_sum_pow (s:=Finset.univ) (f:=fun i ↦ V i p) (fun i _ ↦ hV₀ i p) 7
    have hCard : (Fintype.card (Option (Fin 4)):ℝ) = 5 := by norm_num
    simpa only [W,Finset.card_univ,hCard] using h
  let D := 5^7*((1+K)^8+∑ i, ∫ p, |X i p|^8 ∂μ)
  have hR : Integrable (fun p ↦ 5^7*∑ i, (V i p)^8) μ :=
    (integrable_finsetSum _ (fun i _ ↦ hV₈ i)).const_mul _
  have hW₈ : Integrable (fun p ↦ (W p)^8) μ := by
    apply hR.mono' (hMeasW.pow_const 8).aestronglyMeasurable
    exact ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (hW₁ p)) _)]; exact hWpow p
  have hWint : (∫ p, (W p)^8 ∂μ) ≤ D := by
    refine (integral_mono hW₈ hR hWpow).trans_eq ?_
    unfold D
    rw [integral_const_mul,integral_finsetSum Finset.univ (fun i _ ↦ hV₈ i),Fintype.sum_option]
    simp [V]
  have hL₄ : MemLp (fun p ↦ (W p)^4) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hMeasW.pow_const 4).aestronglyMeasurable).mpr
    simpa only [← pow_mul] using hW₈
  have hInt₄ := hL₄.integrable (by norm_num)
  have hIntX : Integrable (fun p ↦ ∏ i, X i p) μ := by
    refine hInt₄.mono' (Finset.measurable_fun_prod _ (fun i _ ↦ hX i)).aestronglyMeasurable ?_
    exact ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs,Finset.abs_prod]
      calc
        _ ≤ ∏ _ : Fin 4, W p := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hXW p i)
        _ = _ := by simp
  have hIntY : Integrable (fun p ↦ ∏ i, Y i p) μ := by
    refine hInt₄.mono' (Finset.measurable_fun_prod _ (fun i _ ↦ hY i)).aestronglyMeasurable ?_
    filter_upwards [ae_all_iff.mpr hYB] with p hp
    rw [Real.norm_eq_abs,Finset.abs_prod]
    calc
      _ ≤ ∏ _ : Fin 4, W p := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ (hp i).trans (hWY p))
      _ = _ := by simp
  have hDInt (i : Fin 4) : Integrable (fun p ↦ |X i p-Y i p| * (W p)^4) μ := by
    convert (hDiff i).norm.integrable_mul hL₄ using 1
  rw [← integral_sub hIntX hIntY,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ p, ∑ i, |X i p-Y i p| * (W p)^4 ∂μ := by
      refine norm_integral_le_of_norm_le (integrable_finsetSum _ (fun i _ ↦ hDInt i)) ?_
      filter_upwards [ae_all_iff.mpr hYB] with p hp
      change |(∏ i, X i p)-(∏ i, Y i p)| ≤ _
      have h := abs_finset_prod_sub_le (Finset.univ : Finset (Fin 4)) (fun i ↦ X i p) (fun i ↦ Y i p)
        (hW₁ p) (fun i _ ↦ hXW p i) (fun i _ ↦ (hp i).trans (hWY p))
      rw [← Finset.sum_mul,mul_comm _ ((W p)^4)]
      simpa only [Finset.card_univ,Fintype.card_fin] using h
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun i _ ↦ hDInt i),Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have h := integral_mul_norm_le_sqrt_integral_sq (hDiff i) hL₄
      simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans (hW₁ _)) _),← pow_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hWint) (Real.sqrt_nonneg _))

theorem abs_integral_four_product_le_of_singleton_factorization
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin 4 → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hX₈ : ∀ i, Integrable (fun p ↦ |X i p|^8) μ)
    (hDiff : ∀ i, MemLp (X i-Y i) 2 μ)
    {M K ε : ℝ} (hK : 0 ≤ K) (hYB : ∀ i, ∀ᵐ p ∂μ, |Y i p| ≤ K)
    (hM : ∀ i, (∫ p, |X i p|^8 ∂μ) ≤ M)
    (hε : ∀ i, (∫ p, (X i p-Y i p)^2 ∂μ) ≤ ε)
    (hMean : (∫ p, X 0 p ∂μ) = 0)
    (hFac : (∫ p, ∏ i, Y i p ∂μ) =
      (∫ p, Y 0 p ∂μ)*(∫ p, ∏ i : Fin 3, Y i.succ p ∂μ)) :
    |∫ p, ∏ i, X i p ∂μ| ≤
      Real.sqrt ε*(4*Real.sqrt (5^7*((1+K)^8+4*M))+K^3) := by
  let D (p : Ω) := X 0 p-Y 0 p
  have hD : MemLp D 2 μ := hDiff 0
  have hYInt : Integrable (Y 0) μ := by
    apply (integrable_const K).mono' (hY 0).aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hYB 0
  have hXInt : Integrable (X 0) μ := by
    have he : X 0 = D+Y 0 := by
      funext p
      change X 0 p = X 0 p-Y 0 p+Y 0 p
      ring
    rw [he]
    exact (hD.integrable (by norm_num)).add hYInt
  have hY₀ : |∫ p, Y 0 p ∂μ| ≤ Real.sqrt ε := by
    have he : (∫ p, D p ∂μ) = -(∫ p, Y 0 p ∂μ) := by
      unfold D
      rw [integral_sub hXInt hYInt,hMean,zero_sub]
    rw [← abs_neg (∫ p, Y 0 p ∂μ),← he]
    exact abs_integral_le_integral_abs.trans
      ((integral_abs_le_sqrt_integral_sq hD).trans (Real.sqrt_le_sqrt (hε 0)))
  have hTail : |∫ p, ∏ i : Fin 3, Y i.succ p ∂μ| ≤ K^3 := by
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ:=μ) (C:=K^3)
      (f:=fun p ↦ ∏ i : Fin 3, Y i.succ p) (by
        filter_upwards [ae_all_iff.mpr hYB] with p hp
        rw [Real.norm_eq_abs,Finset.abs_prod]
        calc
          _ ≤ ∏ _ : Fin 3, K := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hp i.succ)
          _ = _ := by simp)
    simpa only [integral_const,probReal_univ,one_smul,mul_one] using h
  have hP := abs_integral_four_product_sub_le hX hY hX₈ hDiff hK hYB
  have hS : (∑ i, Real.sqrt (∫ p, (X i p-Y i p)^2 ∂μ)) ≤ 4*Real.sqrt ε := by
    calc
      _ ≤ ∑ _ : Fin 4, Real.sqrt ε := Finset.sum_le_sum (fun i _ ↦ Real.sqrt_le_sqrt (hε i))
      _ = _ := by simp
  have hI : (∑ i, ∫ p, |X i p|^8 ∂μ) ≤ 4*M := by
    calc
      _ ≤ ∑ _ : Fin 4, M := Finset.sum_le_sum (fun i _ ↦ hM i)
      _ = _ := by simp
  have hJ : 5^7*((1+K)^8+∑ i, ∫ p, |X i p|^8 ∂μ) ≤ 5^7*((1+K)^8+4*M) := by
    gcongr
  have hP' := hP.trans (mul_le_mul hS (Real.sqrt_le_sqrt hJ)
    (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hY' : |∫ p, ∏ i, Y i p ∂μ| ≤ Real.sqrt ε*K^3 := by
    rw [hFac,abs_mul]
    exact mul_le_mul hY₀ hTail (abs_nonneg _) (Real.sqrt_nonneg _)
  have he : (∫ p, ∏ i, X i p ∂μ) =
      ((∫ p, ∏ i, X i p ∂μ)-(∫ p, ∏ i, Y i p ∂μ))+(∫ p, ∏ i, Y i p ∂μ) := by ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hP' hY').trans_eq (by ring))

end NHBandPoisson
