module

public import NHBandPoisson.GinibreLogDetTaylor

/-! The logarithm of the microscopic angular determinant keeps its trace
term at fixed rank, with a summable quadratic error. -/

@[expose] public noncomputable section

open Matrix Filter Set
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem exists_crossoverSourceDeterminant_log_trace_bound :
    ∃ δ > 0, ∃ C ≥ 0, ∀ E : M, ‖E‖ ≤ δ →
      ((1 : M) + E).det ≠ 0 ∧
      ‖Complex.log ((1 : M) + E).det - E.trace‖ ≤ C * ‖E‖ ^ 2 := by
  obtain ⟨s, hs, hTaylor⟩ := exists_norm_ginibreAngularLog_sub_cubicInDeviation_le (k := k)
  have hDet : Continuous (fun E : M ↦ ((1 : M) + E).det) :=
    (continuous_const.add continuous_id).matrix_det
  have hNZ : ∀ᶠ E : M in 𝓝 0, ((1 : M) + E).det ≠ 0 :=
    hDet.continuousAt.eventually_ne (by simp)
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp hNZ
  let δ := min 1 (min s (r / 2))
  let C := 4 * (k : ℝ)^5 + (k : ℝ)^2 / 2 + (k : ℝ)^3 / 3
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hs (by positivity))
  refine ⟨δ, hδ, C, by unfold C; positivity, ?_⟩
  intro E hE
  have hE₁ : ‖E‖ ≤ 1 := hE.trans (min_le_left _ _)
  have hE₂ : ‖E‖ ^ 3 ≤ ‖E‖ ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hE₁
  have hE₄ : ‖E‖ ^ 4 ≤ ‖E‖ ^ 2 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) hE₁).trans hE₂
  refine ⟨hR (by rw [dist_zero_right]; exact
    (hE.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (by linarith)), ?_⟩
  let P := ginibreAngularLogCubicInDeviation 0 E
  have hT : ‖Complex.log ((1 : M) + E).det - P‖ ≤ 4 * (k : ℝ)^5 * ‖E‖ ^ 2 :=
    (by simpa only [P, Complex.ofReal_zero, zero_mul, add_zero] using
      hTaylor E (hE.trans ((min_le_right _ _).trans (min_le_left _ _))) 0 le_rfl zero_le_one :
      ‖Complex.log ((1 : M) + E).det - P‖ ≤ 4 * (k : ℝ)^5 * ‖E‖ ^ 4).trans
        (mul_le_mul_of_nonneg_left hE₄ (by positivity))
  have hSq : ‖(E ^ 2).trace‖ ≤ (k : ℝ)^2 * ‖E‖ ^ 2 := by
    rw [pow_two E]
    refine (norm_trace_le_card_mul_entrywise_norm _).trans ?_
    exact (mul_le_mul_of_nonneg_left (norm_mul_matrix_entrywise_le E E) (by positivity)).trans_eq
      (by ring)
  have hCub : ‖(E ^ 3).trace‖ ≤ (k : ℝ)^3 * ‖E‖ ^ 2 := by
    calc
      _ ≤ (k : ℝ) * ‖E ^ 3‖ := norm_trace_le_card_mul_entrywise_norm _
      _ ≤ (k : ℝ)^3 * ‖E‖ ^ 3 := by
        rw [show E ^ 3 = E * E * E by noncomm_ring]
        have h := (norm_mul_matrix_entrywise_le (E * E) E).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_mul_matrix_entrywise_le E E) (by positivity))
            (norm_nonneg E))
        exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left hE₂ (by positivity)
  have hP : ‖P - E.trace‖ ≤ ((k : ℝ)^2 / 2 + (k : ℝ)^3 / 3) * ‖E‖ ^ 2 := by
    rw [show P - E.trace = -(E ^ 2).trace / 2 + (E ^ 3).trace / 3 by
      simp only [P, ginibreAngularLogCubicInDeviation, Complex.ofReal_zero, sub_zero, one_mul]
      ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_neg, norm_div]
    norm_num only [Complex.norm_ofNat]
    exact (add_le_add (div_le_div_of_nonneg_right hSq (by norm_num))
      (div_le_div_of_nonneg_right hCub (by norm_num))).trans_eq (by ring)
  rw [show Complex.log ((1 : M) + E).det - E.trace =
      (Complex.log ((1 : M) + E).det - P) + (P - E.trace) by abel]
  exact (norm_add_le _ _).trans ((add_le_add hT hP).trans_eq (by unfold C; ring))

theorem exists_norm_crossoverSourceDeterminant_sub_exp_le :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {L n : ℕ} {N K : ℝ}, 0 < N → 0 ≤ K →
      K / N ≤ δ → C * K^2 * ((n : ℝ) * L / N) / N ≤ 1 →
      ∀ B : Fin L → M, (∀ i, ‖B i‖ ≤ K) →
      ‖(∏ i, ((1 : M) + (N : ℂ)⁻¹ • B i).det ^ n) -
        Complex.exp ((n : ℂ) * (N : ℂ)⁻¹ * ∑ i, (B i).trace)‖ ≤
      2 * Real.exp ((k : ℝ) * K * ((n : ℝ) * L / N)) *
        (C * K^2 * ((n : ℝ) * L / N) / N) := by
  obtain ⟨δ, hδ, C, hC, hTaylor⟩ := exists_crossoverSourceDeterminant_log_trace_bound (k := k)
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro L n N K hN hK hδN hErr B hB
  let E (i : Fin L) := (N : ℂ)⁻¹ • B i
  let P := (n : ℂ) * ∑ i, Complex.log ((1 : M) + E i).det
  let Q := (n : ℂ) * ∑ i, (E i).trace
  have hE (i : Fin L) : ‖E i‖ ≤ K / N := by
    dsimp only [E]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hB i) (inv_nonneg.mpr hN.le)
  have hProd : Complex.exp P = ∏ i, ((1 : M) + E i).det ^ n := by
    unfold P
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.exp_nat_mul, Complex.exp_log (hTaylor _ ((hE i).trans hδN)).1]
  have hQ : Q = (n : ℂ) * (N : ℂ)⁻¹ * ∑ i, (B i).trace := by
    simp only [Q, E, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hPQ : ‖P - Q‖ ≤ C * K^2 * ((n : ℝ) * L / N) / N := by
    unfold P Q
    rw [← mul_sub, norm_mul, Complex.norm_natCast, ← Finset.sum_sub_distrib]
    calc
      _ ≤ (n : ℝ) * ∑ i, ‖Complex.log ((1 : M) + E i).det - (E i).trace‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) * ∑ _i : Fin L, C * (K / N)^2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
        exact (hTaylor _ ((hE i).trans hδN)).2.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hE i) 2) hC)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hQB : ‖Q‖ ≤ (k : ℝ) * K * ((n : ℝ) * L / N) := by
    unfold Q
    rw [norm_mul, Complex.norm_natCast]
    calc
      _ ≤ (n : ℝ) * ∑ i, ‖(E i).trace‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) * ∑ _i : Fin L, (k : ℝ) * (K / N) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
        exact (norm_trace_le_card_mul_entrywise_norm _).trans
          (mul_le_mul_of_nonneg_left (hE i) (Nat.cast_nonneg _))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  change ‖(∏ i, ((1 : M) + E i).det ^ n) - _‖ ≤ _
  rw [← hProd, ← hQ, show Complex.exp P - Complex.exp Q =
      Complex.exp Q * (Complex.exp (P - Q) - 1) by
      rw [mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one]]
  calc
    _ = ‖Complex.exp Q‖ * ‖Complex.exp (P - Q) - 1‖ := norm_mul _ _
    _ ≤ Real.exp ((k : ℝ) * K * ((n : ℝ) * L / N)) *
        (2 * (C * K^2 * ((n : ℝ) * L / N) / N)) :=
      mul_le_mul
        ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hQB))
        ((Complex.norm_exp_sub_one_le (hPQ.trans hErr)).trans (by gcongr))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem tendsto_crossoverSourceDeterminant
    {L n : ℕ → ℕ} {N : ℕ → ℝ} (B : ∀ j, Fin (L j) → M) {S : ℂ} {K : ℝ}
    (hN : Tendsto N atTop atTop)
    (hBound : ∀ᶠ j in atTop, ∀ i, ‖B j i‖ ≤ K)
    (hScale : Tendsto (fun j ↦ (n j : ℝ) * (L j : ℝ) / N j) atTop (𝓝 1))
    (hMean : Tendsto (fun j ↦ (∑ i, (B j i).trace) / (L j : ℂ)) atTop (𝓝 S)) :
    Tendsto (fun j ↦ ∏ i, ((1 : M) + (N j : ℂ)⁻¹ • B j i).det ^ n j)
      atTop (𝓝 (Complex.exp S)) := by
  obtain ⟨δ, hδ, C, hC, hTaylor⟩ := exists_crossoverSourceDeterminant_log_trace_bound (k := k)
  let E (j : ℕ) (i : Fin (L j)) := (N j : ℂ)⁻¹ • B j i
  let P (j : ℕ) := (n j : ℂ) * ∑ i, Complex.log ((1 : M) + E j i).det
  let Q (j : ℕ) := (n j : ℂ) * ∑ i, (E j i).trace
  let scale (j : ℕ) := (n j : ℝ) * (L j : ℝ) / N j
  have hNpos : ∀ᶠ j in atTop, 0 < N j := hN.eventually_gt_atTop 0
  have hInv : Tendsto (fun j ↦ (N j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN
  have hKsmall : ∀ᶠ j in atTop, K / N j ≤ δ := by
    have h := (hInv.const_mul K).eventually_le_const (by simpa using hδ : K * 0 < δ)
    simpa only [div_eq_mul_inv] using h
  have hSmall : ∀ᶠ j in atTop, 0 < N j ∧ ∀ i, ‖E j i‖ ≤ K / N j ∧ ‖E j i‖ ≤ δ := by
    filter_upwards [hNpos, hBound, hKsmall] with j hj hB hδj
    refine ⟨hj, fun i ↦ ?_⟩
    have h : ‖E j i‖ ≤ K / N j := by
      dsimp only [E]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hj.le, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hB i) (by positivity)
    exact ⟨h, h.trans hδj⟩
  have hProd : (fun j ↦ Complex.exp (P j)) =ᶠ[atTop]
      (fun j ↦ ∏ i, ((1 : M) + E j i).det ^ n j) := by
    filter_upwards [hSmall] with j hj
    unfold P
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.exp_nat_mul, Complex.exp_log (hTaylor _ (hj.2 i).2).1]
  have hQ : Tendsto Q atTop (𝓝 S) := by
    have hSc : Tendsto (fun j ↦ (scale j : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      have h := (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.comp hScale
      rw [Complex.ofReal_one] at h
      exact h
    have hProduct := hSc.mul hMean
    rw [one_mul] at hProduct
    apply hProduct.congr'
    filter_upwards [hNpos] with j _
    by_cases hL : L j = 0
    · let : IsEmpty (Fin (L j)) := ⟨fun i ↦ Fin.elim0 (i.cast hL)⟩
      simp [scale, Q]
    · have hL' : (L j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL
      simp only [scale, Q, E, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp
  have hErr : ∀ᶠ j in atTop, ‖P j - Q j‖ ≤ (C * K ^ 2) * scale j * (N j)⁻¹ := by
    filter_upwards [hSmall] with j hj
    change ‖(n j : ℂ) * (∑ i, Complex.log ((1 : M) + E j i).det) -
      (n j : ℂ) * (∑ i, (E j i).trace)‖ ≤ _
    rw [← mul_sub, norm_mul, Complex.norm_natCast, ← Finset.sum_sub_distrib]
    calc
      _ ≤ (n j : ℝ) * ∑ i, ‖Complex.log ((1 : M) + E j i).det - (E j i).trace‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)
      _ ≤ (n j : ℝ) * ∑ _i : Fin (L j), C * (K / N j)^2 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum fun i _ ↦ (hTaylor _ (hj.2 i).2).2.trans ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hj.2 i).1 2) hC
      _ = _ := by simp only [scale, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; ring
  have hErrLim : Tendsto (fun j ↦ ‖P j - Q j‖) atTop (𝓝 0) := by
    have h : Tendsto (fun j ↦ (C * K ^ 2) * scale j * (N j)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hScale.const_mul (C * K ^ 2)).mul hInv
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hErr h
  have hP : Tendsto P atTop (𝓝 S) := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.mpr hErrLim).add hQ
    simpa only [sub_add_cancel, zero_add] using h
  exact (Complex.continuous_exp.continuousAt.tendsto.comp hP).congr' hProd

end NHBandPoisson
