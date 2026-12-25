module

public import NHBandPoisson.CrossoverFrameSitePowerSum

/-! The standardized frame-coordinate norm is controlled by the
sum of the real-coordinate powers, with constants depending only on degree. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

private theorem pi_norm_pow_le_of_each {I : Type*} [Fintype I] {E : Type*} [NormedAddCommGroup E]
    (x : I → E) {p : ℕ} (hp : 0 < p) {A : ℝ} (hA : 0 ≤ A)
    (hx : ∀ i, ‖x i‖ ^ p ≤ A) : ‖x‖ ^ p ≤ A := by
  by_contra! hBad
  have hPos : 0 < ‖x‖ := by
    by_contra! hn
    have hZero : ‖x‖ = 0 := le_antisymm hn (norm_nonneg _)
    rw [hZero, zero_pow hp.ne'] at hBad
    exact (not_lt_of_ge hA) hBad
  have hLess (i : I) : ‖x i‖ < ‖x‖ := by
    by_contra! hi
    exact (not_lt_of_ge ((pow_le_pow_left₀ (norm_nonneg _) hi p).trans (hx i))) hBad
  exact (lt_irrefl _) ((pi_norm_lt_iff hPos).2 hLess)

private theorem norm_complex_real_smul_pow_le (s : ℝ) (z : ℂ) (p : ℕ) :
    ‖s • z‖ ^ p ≤ (2 : ℝ) ^ p * (|s * z.re| ^ p + |s * z.im| ^ p) := by
  let a := |s * z.re|
  let b := |s * z.im|
  have hab : ‖s • z‖ ≤ a + b := by
    have h := Complex.norm_le_abs_re_add_abs_im (s • z)
    simpa only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, a, b] using h
  have hsum : a + b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc
    _ ≤ (2 * max a b) ^ p := pow_le_pow_left₀ (norm_nonneg _) (hab.trans hsum) _
    _ = (2 : ℝ) ^ p * (max a b) ^ p := mul_pow _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)

theorem norm_crossoverFrameSite_pow_le {k : ℕ} (x : HermitianMatrixCoordinates k)
    (s : ℝ) {p : ℕ} (hp : 0 < p) :
    ‖s • x‖ ^ p ≤ (2 : ℝ) ^ p * crossoverFrameSitePowerSum s p x := by
  let A := crossoverFrameSitePowerSum s p x
  have hA : 0 ≤ A := crossoverFrameSitePowerSum_nonneg _ _ _
  have hReal (j : Fin k) : |s * x.1 j| ^ p ≤ A := by
    unfold A crossoverFrameSitePowerSum
    exact (Finset.single_le_sum (f := fun j : Fin k ↦ |s * x.1 j| ^ p)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hComplex (a : FlagLowerEntry k) : |s * (x.2 a).re| ^ p + |s * (x.2 a).im| ^ p ≤ A := by
    unfold A crossoverFrameSitePowerSum
    rw [Fintype.sum_prod_type]
    have hr : |s * (x.2 a).re| ^ p + |s * (x.2 a).im| ^ p =
        ∑ b : Fin 2, |s * ginibreComplexVectorRealification x.2 (a,b)| ^ p := by
      rw [Fin.sum_univ_two]
      rfl
    rw [hr]
    exact (Finset.single_le_sum
      (f := fun a : FlagLowerEntry k ↦ ∑ b : Fin 2, |s * ginibreComplexVectorRealification x.2 (a,b)| ^ p)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hB : 0 ≤ (2 : ℝ) ^ p * A := by positivity
  have h₁ : ‖(s • x).1‖ ^ p ≤ (2 : ℝ) ^ p * A := by
    apply pi_norm_pow_le_of_each _ hp hB
    intro j
    change ‖s * x.1 j‖ ^ p ≤ _
    rw [Real.norm_eq_abs]
    exact (hReal j).trans (le_mul_of_one_le_left hA (one_le_pow₀ (by norm_num)))
  have h₂ : ‖(s • x).2‖ ^ p ≤ (2 : ℝ) ^ p * A := by
    apply pi_norm_pow_le_of_each _ hp hB
    intro a
    change ‖s • x.2 a‖ ^ p ≤ _
    exact (norm_complex_real_smul_pow_le s (x.2 a) p).trans
      (mul_le_mul_of_nonneg_left (hComplex a) (by positivity))
  rw [Prod.norm_def]
  rcases le_total ‖(s • x).1‖ ‖(s • x).2‖ with h | h
  · simpa only [max_eq_right h, A] using h₂
  · simpa only [max_eq_left h, A] using h₁

theorem norm_crossoverFramePair_pow_le {k : ℕ} (x y : HermitianMatrixCoordinates k)
    (s : ℝ) {p : ℕ} (hp : 0 < p) :
    ‖s • (x, y)‖ ^ p ≤ (2 : ℝ) ^ p *
      (crossoverFrameSitePowerSum s p x + crossoverFrameSitePowerSum s p y) := by
  rw [Prod.norm_def]
  change max ‖s • x‖ ‖s • y‖ ^ p ≤ _
  rcases le_total ‖s • x‖ ‖s • y‖ with h | h
  · rw [max_eq_right h]
    exact (norm_crossoverFrameSite_pow_le y s hp).trans
      (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (crossoverFrameSitePowerSum_nonneg _ _ _)) (by positivity))
  · rw [max_eq_left h]
    exact (norm_crossoverFrameSite_pow_le x s hp).trans
      (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (crossoverFrameSitePowerSum_nonneg _ _ _)) (by positivity))

end NHBandPoisson
