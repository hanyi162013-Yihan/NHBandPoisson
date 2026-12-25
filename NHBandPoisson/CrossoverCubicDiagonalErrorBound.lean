module

public import NHBandPoisson.CrossoverCubicDiagonalWickProjection

/-! Deterministic bounds for the diagonal mean error in terms of
the sums of centered local pairs and the sums of frame entries. -/

@[expose] public noncomputable section

namespace NHBandPoisson

local notation "A[" k "]" => Fin 3 → Fin 2 × GinibreHermitianComponent (k + 1)

theorem sum_crossoverCubicMeanError_eq {k L : ℕ} (v : Fin 2 → Fin 2 → ℝ) (r : A[k])
    (x : Fin L → Fin 3 → ℂ) (m : Fin 3 → ℂ) :
    let S (a : Fin 3) := ∑ i, x i a
    let Q (a b : Fin 3) := ∑ i, (x i a * x i b - crossoverFrameComplexPairCovariance v (r a) (r b))
    (∑ i, crossoverCubicMeanError v r (x i) m) =
      -(m 2 * Q 0 1) - m 1 * Q 0 2 - m 0 * Q 1 2 +
        (m 0 * m 1 * S 2 + m 0 * m 2 * S 1 + m 1 * m 2 * S 0) -
        (L : ℂ) * (m 0 * m 1 * m 2) := by
  intro S Q
  unfold S Q crossoverCubicMeanError
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem norm_sum_crossoverCubicMeanError_le {k L : ℕ} (v : Fin 2 → Fin 2 → ℝ) (r : A[k])
    (x : Fin L → Fin 3 → ℂ) (m : Fin 3 → ℂ) {M S Q : ℝ}
    (hM : 0 ≤ M)
    (hm : ∀ a, ‖m a‖ ≤ M) (hs : ∀ a, ‖∑ i, x i a‖ ≤ S)
    (hq : ∀ a b, ‖∑ i, (x i a * x i b - crossoverFrameComplexPairCovariance v (r a) (r b))‖ ≤ Q) :
    ‖∑ i, crossoverCubicMeanError v r (x i) m‖ ≤ 3 * M * Q + 3 * M^2 * S + (L : ℝ) * M^3 := by
  rw [sum_crossoverCubicMeanError_eq]
  let q (a b : Fin 3) := ∑ i, (x i a * x i b - crossoverFrameComplexPairCovariance v (r a) (r b))
  let z (a : Fin 3) := ∑ i, x i a
  change ‖-(m 2 * q 0 1) - m 1 * q 0 2 - m 0 * q 1 2 +
    (m 0 * m 1 * z 2 + m 0 * m 2 * z 1 + m 1 * m 2 * z 0) -
    (L : ℂ) * (m 0 * m 1 * m 2)‖ ≤ _
  have h₁ (a b c : Fin 3) : ‖m a * q b c‖ ≤ M * Q := by
    rw [norm_mul]
    exact mul_le_mul (hm _) (hq _ _) (norm_nonneg _) hM
  have h₂ (a b c : Fin 3) : ‖m a * m b * z c‖ ≤ M^2 * S := by
    simp only [norm_mul, pow_two]
    gcongr
    · exact hm _
    · exact hm _
    · exact hs _
  have h₃ : ‖(L : ℂ) * (m 0 * m 1 * m 2)‖ ≤ (L : ℝ) * M^3 := by
    rw [norm_mul, Complex.norm_natCast, norm_mul, norm_mul, show M^3 = M*M*M by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul (hm 0) (hm 1) (norm_nonneg _) hM) (hm 2) (norm_nonneg _) (mul_nonneg hM hM))
      (Nat.cast_nonneg L)
  calc
    _ ≤ ‖m 2 * q 0 1‖ + ‖m 1 * q 0 2‖ + ‖m 0 * q 1 2‖ +
        (‖m 0 * m 1 * z 2‖ + ‖m 0 * m 2 * z 1‖ + ‖m 1 * m 2 * z 0‖) +
        ‖(L : ℂ) * (m 0 * m 1 * m 2)‖ := by
      apply (norm_sub_le _ _).trans
      apply add_le_add_left
      apply (norm_add_le _ _).trans
      apply add_le_add
      · apply (norm_sub_le _ _).trans
        apply add_le_add_left
        exact (norm_sub_le _ _).trans_eq (by rw [norm_neg])
      · exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ M * Q + M * Q + M * Q + (M^2 * S + M^2 * S + M^2 * S) + (L : ℝ) * M^3 :=
      add_le_add (add_le_add (add_le_add (add_le_add (h₁ 2 0 1) (h₁ 1 0 2)) (h₁ 0 1 2))
        (add_le_add (add_le_add (h₂ 0 1 2) (h₂ 0 2 1)) (h₂ 1 2 0))) h₃
    _ = _ := by ring

theorem norm_sum_crossoverCubicMeanError_le_of_sqrt_bounds {k L : ℕ} (hL : 0 < L)
    (v : Fin 2 → Fin 2 → ℝ) (r : A[k]) (y : Fin L → HermitianMatrixCoordinates (k + 1))
    (x : Fin L → Fin 3 → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ i d, x i d = crossoverCubicLocalComponent y i (r d))
    (hs : ∀ a, ‖∑ i, x i a‖ ≤ R * Real.sqrt L)
    (hq : ∀ a b, ‖∑ i, (x i a * x i b - crossoverFrameComplexPairCovariance v (r a) (r b))‖ ≤ R * Real.sqrt L) :
    ‖∑ i, crossoverCubicMeanError v r (x i) (fun d ↦ crossoverCubicDiagonalMean y (r d).2)‖ ≤
      3 * R^2 + 4 * R^3 := by
  let l := Real.sqrt (L : ℝ)
  have hl₀ : 0 < l := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
  have hl : 1 ≤ l := Real.one_le_sqrt.mpr (by exact_mod_cast hL)
  have hlq : l^2 = L := Real.sq_sqrt (Nat.cast_nonneg _)
  have hm (a : Fin 3) : ‖crossoverCubicDiagonalMean y (r a).2‖ ≤ R / l := by
    specialize hs a
    simp_rw [hx] at hs
    generalize ha : r a = z at hs ⊢
    rcases z with ⟨s, d | d⟩
    · have hC : (∑ i, crossoverCubicLocalComponent y i (s, Sum.inl d)) = (L : ℂ) *
          crossoverCubicDiagonalMean y (.inl d) :=
        sum_crossoverCubicLocalComponent_eq_diagonalMean hL y (s, .inl d) ⟨d, rfl⟩
      rw [hC, norm_mul, Complex.norm_natCast] at hs
      change (L : ℝ) * ‖crossoverCubicDiagonalMean y (.inl d)‖ ≤ R * l at hs
      change ‖crossoverCubicDiagonalMean y (.inl d)‖ ≤ R / l
      rw [← hlq] at hs
      apply (le_div_iff₀ hl₀).2
      apply (mul_le_mul_iff_right₀ hl₀).1
      nlinarith only [hs]
    · simpa [crossoverCubicDiagonalMean] using (div_nonneg hR hl₀.le)
  have h := norm_sum_crossoverCubicMeanError_le v r x _ (div_nonneg hR hl₀.le) hm hs hq
  refine h.trans ?_
  change 3 * (R / l) * (R * l) + 3 * (R / l)^2 * (R * l) + (L : ℝ) * (R / l)^3 ≤ _
  rw [← hlq]
  have he : 3 * (R / l) * (R * l) + 3 * (R / l)^2 * (R * l) + l^2 * (R / l)^3 =
      3 * R^2 + 4 * R^3 / l := by field_simp; ring
  rw [he]
  have hPos : 0 ≤ 4 * R^3 := by positivity
  have hMul := mul_le_mul_of_nonneg_right hl hPos
  have hDiv : 4 * R^3 / l ≤ 4 * R^3 := (div_le_iff₀ hl₀).2 (by simpa [mul_comm] using hMul)
  exact add_le_add_right hDiv _

end NHBandPoisson
