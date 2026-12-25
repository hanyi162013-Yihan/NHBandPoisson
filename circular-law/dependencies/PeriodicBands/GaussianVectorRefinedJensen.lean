module

public import PeriodicBands.GaussianVectorFiniteMoments
public import PeriodicBands.GaussianVectorBlockNonzero
public import PeriodicBands.GaussianVectorBlockLogConcentration
public import EllipticLaw.Appendix.BernsteinJensenGap

/-! # The analytic Gaussian-sector Jensen comparison uses the actual polynomial fourth-to-second moment ratio, with all logarithm, moment, and concentration hypotheses discharged -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

theorem gaussian_vector_block_refined_jensen_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 0 < N →
      ∀ (k : Fin N → ℕ) (α : Type*) [Fintype α] (κ : Type*) [Fintype κ]
      (S : Finset (Fin N)) (coeff : α → κ → ℂ)
      (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ)
      (x₀ : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))),
      gaussianVectorBlockPolynomial k S coeff a x₀ ≠ 0 →
      let μ := Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))
      let P := gaussianVectorBlockPolynomial k S coeff a
      let Q := Real.log (∫ x, ‖P x‖ ^ 4 ∂μ) - 2 * Real.log (∫ x, ‖P x‖ ^ 2 ∂μ) + Real.log 8
      0 ≤ Real.log (∫ x, ‖P x‖ ^ 2 ∂μ) / 2 - ∫ x, Real.log ‖P x‖ ∂μ ∧
      Real.log (∫ x, ‖P x‖ ^ 2 ∂μ) / 2 - (∫ x, Real.log ‖P x‖ ∂μ) ≤
        Real.log 2 / 2 + Real.sqrt ((N : ℝ) * (Q / c)) + Q / c := by
  obtain ⟨c, C, hc, hC, hConc⟩ := gaussian_vector_multiaffine_log_concentration_C10
  refine ⟨c, hc, ?_⟩
  intro N hN k α _ κ _ S coeff a x₀ hx₀
  dsimp only
  let μ := Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))
  let P := gaussianVectorBlockPolynomial k S coeff a
  let F := fun x => Real.log ‖P x‖
  have hP : Continuous P := gaussian_vector_block_polynomial_continuous k S coeff a
  have hData := gaussian_multiaffine_vector_log_bounds_C9 k a S κ coeff
  have hNonzero := gaussian_vector_block_nonzero_ae k S coeff a x₀ hx₀
  have hExp2 : ∀ᵐ x ∂μ, Real.exp (2 * F x) = ‖P x‖ ^ 2 := by
    filter_upwards [hNonzero] with x hx
    dsimp only [F]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.exp_log (pow_pos (norm_pos_iff.mpr hx) 2)
  have hExp4 : ∀ᵐ x ∂μ, Real.exp (4 * F x) = ‖P x‖ ^ 4 := by
    filter_upwards [hNonzero] with x hx
    dsimp only [F]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.exp_log (pow_pos (norm_pos_iff.mpr hx) 4)
  have hFour := gaussian_vector_block_norm_four_integrable k S coeff a
  have hi2 : Integrable (fun x => Real.exp (2 * F x)) μ := hData.energy_integrable.congr (hExp2.mono (fun x hx => hx.symm))
  have hi4 : Integrable (fun x => Real.exp (4 * F x)) μ := hFour.congr (hExp4.mono (fun x hx => hx.symm))
  have hM2 : mgf F μ 2 = ∫ x, ‖P x‖ ^ 2 ∂μ := integral_congr_ae hExp2
  have hM4 : mgf F μ 4 = ∫ x, ‖P x‖ ^ 4 ∂μ := integral_congr_ae hExp4
  have hTail (t : ℝ) (ht : 0 ≤ t) : μ.real {x | t ≤ F x - ∫ y, F y ∂μ} ≤
      2 * Real.exp (-c * min (t ^ 2 / N) t) := by
    apply (measureReal_mono (show {x | t ≤ F x - ∫ y, F y ∂μ} ⊆
      {x | t ≤ |F x - ∫ y, F y ∂μ|} by
        intro x hx
        change t ≤ F x - ∫ y, F y ∂μ at hx
        change t ≤ |F x - ∫ y, F y ∂μ|
        exact hx.trans (le_abs_self _))).trans
    exact (hConc N hN k α κ S coeff a).1 t ht
  have h := bernstein_jensen_gap_bound μ hP.measurable.norm.log hData.log_integrable hi2 hi4
    hc (by exact_mod_cast hN) hTail
  dsimp only at h
  rw [hM2, hM4] at h
  exact h

end PeriodicBands
