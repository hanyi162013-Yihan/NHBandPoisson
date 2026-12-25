module

public import PeriodicBands.GaussianDeterminantRowPolynomial
public import PeriodicBands.GaussianScalarRefinedJensen
public import PeriodicBands.GaussianBlockFiniteMoments
public import PeriodicBands.GaussianRowGroupSampling
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Concentration-to-pressure comparison for an arbitrary affine real-Gaussian matrix -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory EllipticLaw
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

theorem gaussian_determinant_refined_jensen_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∀ b a : Matrix (Fin N) (Fin N) ℂ,
      ∀ x₀ : Fin N → Fin N → ℝ, Matrix.det (fun i j => b i j + a i j * (x₀ i j : ℂ)) ≠ 0 →
      let μ := Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => gaussianReal 0 1))
      let p := fun x : Fin N → Fin N → ℝ => Matrix.det (fun i j => b i j + a i j * (x i j : ℂ))
      let Q := Real.log (∫ x, ‖p x‖ ^ 4 ∂μ) - 2 * Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) + Real.log 8
      Integrable (fun x => Real.log ‖p x‖) μ ∧
      0 ≤ Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) / 2 - ∫ x, Real.log ‖p x‖ ∂μ ∧
      Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) / 2 - (∫ x, Real.log ‖p x‖ ∂μ) ≤
        Real.log 2 / 2 + Real.sqrt ((N : ℝ) * (Q / c)) + Q / c := by
  obtain ⟨c, hc, hRefined⟩ := gaussian_scalar_block_refined_jensen_gap
  refine ⟨c, hc, ?_⟩
  intro N hN b a x₀ hx₀
  let μ := Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => gaussianReal 0 1))
  let ν := Measure.pi (fun _ : Fin N => stdGaussian (EuclideanSpace ℝ (Fin N)))
  let T := gaussianRowGroupReadout N N
  let P := gaussianDeterminantRowPolynomial b a
  let p := fun x : Fin N → Fin N → ℝ => Matrix.det (fun i j => b i j + a i j * (x i j : ℂ))
  let coeff := fun σ : Equiv.Perm (Fin N) => ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let features := gaussianDeterminantRowCoefficients b a
  have hPoint (x : Fin N → Fin N → ℝ) : P (T x) = p x :=
    gaussian_determinant_row_polynomial_eq_det b a (T x)
  have hNonzero : P (T x₀) ≠ 0 := by rw [hPoint]; exact hx₀
  have hBounds := gaussian_scalar_multiaffine_log_bounds_C9 (fun _ : Fin N => N) Finset.univ coeff features
  have hLog : Integrable (fun x => Real.log ‖P x‖) ν := hBounds.2.1
  have hMP : MeasurePreserving T μ ν := gaussian_row_group_readout_measurePreserving N N
  have hLogInt : Integrable (fun x => Real.log ‖p x‖) μ := by
    simpa only [Function.comp_def, hPoint] using hMP.integrable_comp_of_integrable hLog
  have hMoment (m : ℕ) : (∫ x, ‖p x‖ ^ m ∂μ) = ∫ x, ‖P x‖ ^ m ∂ν := by
    have hInt : Integrable (fun x => ‖P x‖ ^ m) ν :=
      (gaussian_block_polynomial_all_nat_memLp (fun _ : Fin N => N) Finset.univ coeff features m).integrable_norm_pow'
    simpa only [Function.comp_def, hPoint] using integral_comp_measurePreserving hMP hInt.aestronglyMeasurable
  have hLogMean : (∫ x, Real.log ‖p x‖ ∂μ) = ∫ x, Real.log ‖P x‖ ∂ν := by
    simpa only [Function.comp_def, hPoint] using integral_comp_measurePreserving hMP hLog.aestronglyMeasurable
  have h := hRefined N hN (fun _ => N) (Equiv.Perm (Fin N)) Finset.univ coeff features (T x₀) hNonzero
  change 0 ≤ Real.log (∫ x, ‖P x‖ ^ 2 ∂ν) / 2 - (∫ x, Real.log ‖P x‖ ∂ν) ∧
    Real.log (∫ x, ‖P x‖ ^ 2 ∂ν) / 2 - (∫ x, Real.log ‖P x‖ ∂ν) ≤
      Real.log 2 / 2 + Real.sqrt ((N : ℝ) *
        ((Real.log (∫ x, ‖P x‖ ^ 4 ∂ν) - 2 * Real.log (∫ x, ‖P x‖ ^ 2 ∂ν) + Real.log 8) / c)) +
      (Real.log (∫ x, ‖P x‖ ^ 4 ∂ν) - 2 * Real.log (∫ x, ‖P x‖ ^ 2 ∂ν) + Real.log 8) / c at h
  rw [← hMoment 2, ← hMoment 4, ← hLogMean] at h
  exact ⟨hLogInt, h.1, h.2⟩

end PeriodicBands
