module

public import PeriodicBands.DoublyStochasticPermanentCost
public import PeriodicBands.ComplexGaussianDeterminantPressureFlat
public import PeriodicBands.GaussianDeterminantPressureRate

/-! # Uniform Gaussian profile pressure needs only double stochasticity and a vanishing maximal entry -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem matching_identity_variance_mask {ι : Type*} [DecidableEq ι] :
    matchingVarianceMask (id : ι → ι) id = (1 : Matrix ι ι ℝ) := by
  ext i j
  rfl

theorem complex_gaussian_profile_pressure :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ}, 0 < N →
      ∀ (laws : Fin N → Fin N → CenteredUnitLaw) [∀ i j, IsGaussian (laws i j).law],
      ∀ S : Matrix (Fin N) (Fin N) ℝ, (∀ i j, 0 ≤ S i j) →
      (∀ i, (∑ j, S i j) = 1) → (∀ j, (∑ i, S i j) = 1) →
      ∀ {width : ℕ}, 36 ≤ width → width ≤ 2 * N → ∀ {C : ℝ}, 0 ≤ C →
      (∀ i j, S i j ≤ C / width) → ∀ z : ℂ,
      let μ := complexFlatEntryMeasure (fun p => laws p.1 p.2)
      let p := fun x => (complexVarianceProfileMatrix S 0 x - z • 1).det
      Integrable (fun x => Real.log ‖p x‖) μ ∧
      0 ≤ Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) / 2 - ∫ x, Real.log ‖p x‖ ∂μ ∧
      Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) / 2 - (∫ x, Real.log ‖p x‖ ∂μ) ≤
        N * gaussianDeterminantPressureRate c C 1 width := by
  obtain ⟨c, hc, hPressure⟩ := complex_gaussian_determinant_pressure_flat
  refine ⟨c, hc, ?_⟩
  intro N hN laws _ S hS hRow hCol width hWidth hDim C hC hEntry z
  have hPer := normalized_doubly_stochastic_permanent_log_cost hN S hS hRow hCol (sq_nonneg ‖z‖)
  rw [← matching_identity_variance_mask (ι := Fin N)] at hPer
  have h := hPressure laws (gaussianVarianceCoefficient S) S id id Function.injective_id Function.injective_id
    (gaussian_variance_coefficient_norm S hS) hS (fun i => (hRow i).le) (fun j => (hCol j).le)
    z hWidth C 1 hC (by norm_num) hEntry hN hPer.1 (by simpa only [one_mul] using hPer.2)
  have hPoint (x : Fin N × Fin N → ℂ) :
      complexCoefficientProfileMatrix (gaussianVarianceCoefficient S) (matchingGaussianShift id id z) x =
        complexVarianceProfileMatrix S 0 x - z • 1 := by
    ext i j
    simp only [complexCoefficientProfileMatrix, gaussianVarianceCoefficient, matchingGaussianShift,
      id_eq, complexVarianceProfileMatrix, Matrix.zero_apply, add_zero, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> ring
  simp_rw [hPoint] at h
  exact ⟨h.1, h.2.1, gaussian_determinant_pressure_budget hc (by omega) hDim h.2.2⟩

end PeriodicBands
