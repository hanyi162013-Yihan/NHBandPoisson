module

public import PeriodicBands.ComplexGaussianDeterminantRefinedJensen
public import PeriodicBands.ComplexGaussianMatchingCycleEstimate

/-! # Revised Lemma 2.12 for arbitrary complex Gaussian covariances: no boundary term when permanent cost is linear -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000

theorem complex_gaussian_determinant_pressure :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ} {α : Type*} [DecidableEq α],
      ∀ (laws : Fin N → Fin N → CenteredUnitLaw) [∀ i j, IsGaussian (laws i j).law],
      ∀ (a : Matrix (Fin N) (Fin N) ℂ), ∀ V : Matrix (Fin N) (Fin N) ℝ, ∀ rows cols : Fin N → α,
      Function.Injective rows → Function.Injective cols →
      (∀ i j, ‖a i j‖ ^ 2 = V i j) → (∀ i j, 0 ≤ V i j) → (∀ i, (∑ j, V i j) ≤ 1) → (∀ j, (∑ i, V i j) ≤ 1) →
      ∀ (z : ℂ) {width : ℕ}, 36 ≤ width → ∀ C₀ C₁ : ℝ, 0 ≤ C₀ → 0 ≤ C₁ →
      (∀ i j, V i j ≤ C₀ / width) → 0 < N →
      0 < Matrix.permanent (normalizedAddedProfile V (matchingVarianceMask rows cols) (‖z‖ ^ 2)) →
      -Real.log (Matrix.permanent (normalizedAddedProfile V (matchingVarianceMask rows cols) (‖z‖ ^ 2))) ≤ C₁ * N →
      let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
      let p := fun x : Fin N → Fin N → ℂ => Matrix.det (fun i j => matchingGaussianShift rows cols z i j + a i j * x i j)
      let D := N * gaussianCycleError C₀ C₁ width + Real.log 8
      Integrable (fun x => Real.log ‖p x‖) μ ∧
      0 ≤ Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) / 2 - ∫ x, Real.log ‖p x‖ ∂μ ∧
      Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) / 2 - (∫ x, Real.log ‖p x‖ ∂μ) ≤
        Real.log 2 / 2 + Real.sqrt ((N : ℝ) * (D / c)) + D / c := by
  obtain ⟨c, hc, hRefined⟩ := complex_gaussian_determinant_refined_jensen_gap
  refine ⟨c, hc, ?_⟩
  intro N α _ laws _ a V rows cols hRows hCols hNoise hV hRow hCol z width hWidth C₀ C₁ hC₀ hC₁ hEntry hN hPositive hPer
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let p := fun x : Fin N → Fin N → ℂ => Matrix.det (fun i j => matchingGaussianShift rows cols z i j + a i j * x i j)
  let Q := Real.log (∫ x, ‖p x‖ ^ 4 ∂μ) - 2 * Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) + Real.log 8
  let D := N * gaussianCycleError C₀ C₁ width + Real.log 8
  have hCycle := complex_gaussian_matching_cycle_estimate laws V a rows cols hRows hCols hV hRow hCol hNoise z
    (width := width) (d := 0) hWidth hC₀ (by norm_num : (0 : ℝ) ≤ 0) hEntry
    (by simpa only [Fintype.card_fin] using hN) hPositive
    (by simpa only [Fintype.card_fin, mul_zero, zero_mul, add_zero] using hPer)
  have hPerPos : 0 < Matrix.permanent (V + ‖z‖ ^ 2 • matchingVarianceMask rows cols) := by
    rw [normalizedAddedProfile, Matrix.permanent_smul] at hPositive
    exact (mul_pos_iff_of_pos_left (pow_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2)) _)).mp hPositive
  have hSecond : 0 < ∫ x, ‖p x‖ ^ 2 ∂μ := by rw [hCycle.2.2.1]; exact hPerPos
  have hFourth : 0 < ∫ x, ‖p x‖ ^ 4 ∂μ := by
    have h := (le_div_iff₀ (sq_pos_of_pos hSecond)).mp hCycle.2.2.2.1
    nlinarith
  have h := hRefined N hN laws (matchingGaussianShift rows cols z) a hSecond
  have hLogRatio := Real.log_le_log (lt_of_lt_of_le zero_lt_one hCycle.2.2.2.1) hCycle.2.2.2.2
  rw [Real.log_div hFourth.ne' (sq_pos_of_pos hSecond).ne', Real.log_pow, Real.log_exp] at hLogRatio
  simp only [Nat.cast_ofNat, Fintype.card_fin, mul_zero, zero_mul, zero_add] at hLogRatio
  have hQ : Q ≤ D := by dsimp only [Q, D]; linarith
  have hQuot : Q / c ≤ D / c := div_le_div_of_nonneg_right hQ hc.le
  have hSqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQuot (Nat.cast_nonneg N))
  refine ⟨h.1, h.2.1, ?_⟩
  change Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) / 2 - (∫ x, Real.log ‖p x‖ ∂μ) ≤ _
  have hBound : Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) / 2 - (∫ x, Real.log ‖p x‖ ∂μ) ≤
      Real.log 2 / 2 + Real.sqrt ((N : ℝ) * (Q / c)) + Q / c := h.2.2
  linarith

end PeriodicBands
