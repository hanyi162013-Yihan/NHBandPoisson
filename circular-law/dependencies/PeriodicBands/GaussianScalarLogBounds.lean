module

public import PeriodicBands.GaussianMultiaffineLogBounds

/-! # The scalar formulation of (C.9) uses the literal polynomial second moment and logarithm -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem complex_unit_vector_norm (z : ℂ) :
    ‖(WithLp.toLp 2 (fun _ : Unit => z) : EuclideanSpace ℂ Unit)‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  simp

theorem gaussian_scalar_multiaffine_log_bounds_C9 {N : ℕ} {α : Type*} [Fintype α]
    (k : Fin N → ℕ) (S : Finset (Fin N)) (c : α → ℂ)
    (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ) :
    let μ := Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))
    let P := gaussianBlockPolynomial k S c a
    Integrable (fun x => ‖P x‖ ^ 2) μ ∧
      Integrable (fun x => Real.log ‖P x‖) μ ∧
      Integrable (fun x => (Real.log ‖P x‖ - (1 / 2) * Real.log (∫ y, ‖P y‖ ^ 2 ∂μ)) ^ 2) μ ∧
      0 ≤ (1 / 2) * Real.log (∫ y, ‖P y‖ ^ 2 ∂μ) - ∫ x, Real.log ‖P x‖ ∂μ ∧
      (1 / 2) * Real.log (∫ y, ‖P y‖ ^ 2 ∂μ) - (∫ x, Real.log ‖P x‖ ∂μ) ≤ gaussianLogMeanCost * S.card ∧
      (∫ x, (Real.log ‖P x‖ - (1 / 2) * Real.log (∫ y, ‖P y‖ ^ 2 ∂μ)) ^ 2 ∂μ) ≤
        gaussianLogSquareCost * (S.card : ℝ) ^ 2 := by
  dsimp only
  have h := gaussian_multiaffine_vector_log_bounds_C9 k a S Unit (fun r _ => c r)
  have hNorm (x : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) :
      ‖gaussianVectorBlockPolynomial k S (fun (r : α) (_ : Unit) => c r) a x‖ = ‖gaussianBlockPolynomial k S c a x‖ :=
    complex_unit_vector_norm _
  rcases h with ⟨hEnergy, hLog, hDev, hLower, hUpper, hSquare⟩
  simp_rw [hNorm] at hEnergy hLog hDev hLower hUpper hSquare
  exact ⟨hEnergy, hLog, hDev, sub_nonneg.mpr hUpper, by linarith, hSquare⟩

end PeriodicBands
