module

public import PeriodicBands.GaussianRealArrayReadout

/-! # Lemma C.4 for the literal independent real Gaussian entry array -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

theorem real_gaussian_matching_cycle_estimate_C411 {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (V : Matrix ι ι ℝ) (rows cols : ι → α) (hRows : Function.Injective rows) (hCols : Function.Injective cols)
    (hV : ∀ i j, 0 ≤ V i j) (hVRow : ∀ i, (∑ j, V i j) ≤ 1) (hVCol : ∀ j, (∑ i, V i j) ≤ 1)
    (z : ℂ) {b d : ℕ} (hb : 36 ≤ b) {C₀ C₁ C₂ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hEntry : ∀ i j, V i j ≤ C₀ / b)
    (hN : 0 < Fintype.card ι)
    (hPositive : 0 < Matrix.permanent (normalizedAddedProfile V (matchingVarianceMask rows cols) (‖z‖ ^ 2)))
    (hPerCost : -Real.log (Matrix.permanent (normalizedAddedProfile V (matchingVarianceMask rows cols) (‖z‖ ^ 2))) ≤
      C₁ * Fintype.card ι + C₂ * d * Real.log (b : ℝ)) :
    let μ := Measure.pi (fun _ : ι => Measure.pi (fun _ : ι => gaussianReal 0 1))
    let p := fun x => matchingGaussianDeterminant V rows cols z (gaussianRealComplexArray x)
    Integrable (fun x => ‖p x‖ ^ 2) μ ∧ Integrable (fun x => ‖p x‖ ^ 4) μ ∧
      (∫ x, ‖p x‖ ^ 2 ∂μ) = Matrix.permanent (V + ‖z‖ ^ 2 • matchingVarianceMask rows cols) ∧
      1 ≤ (∫ x, ‖p x‖ ^ 4 ∂μ) / (∫ x, ‖p x‖ ^ 2 ∂μ) ^ 2 ∧
      (∫ x, ‖p x‖ ^ 4 ∂μ) / (∫ x, ‖p x‖ ^ 2 ∂μ) ^ 2 ≤
        Real.exp ((4 * C₂ * Real.log 36) * d + Fintype.card ι * gaussianCycleError C₀ C₁ b) := by
  dsimp only
  rcases gaussian_matching_cycle_estimate_C411 V rows cols hRows hCols hV hVRow hVCol z hb hC₀ hC₂
    hEntry hN hPositive hPerCost with ⟨hi2, hi4, hSecond, hLower, hUpper⟩
  have hMP := gaussian_real_complex_array_measurePreserving (ι := ι)
  have h2 := matching_gaussian_real_moment_integral V rows cols z 2
  have h4 := matching_gaussian_real_moment_integral V rows cols z 4
  refine ⟨hMP.integrable_comp_of_integrable hi2, hMP.integrable_comp_of_integrable hi4, ?_, ?_, ?_⟩
  · exact h2.trans hSecond
  · simpa only [h2, h4] using hLower
  · simpa only [h2, h4] using hUpper

end PeriodicBands
