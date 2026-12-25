module

public import PeriodicBands.ComplexGaussianDeterminantPolynomial
public import PeriodicBands.GaussianDeterminantRefinedJensen

/-! # The refined Gaussian determinant pressure bound holds for every complex Gaussian covariance -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

theorem complex_gaussian_determinant_refined_jensen_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N →
      ∀ (laws : Fin N → Fin N → CenteredUnitLaw) [∀ i j, IsGaussian (laws i j).law],
      ∀ b a : Matrix (Fin N) (Fin N) ℂ,
      let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
      let p := fun x : Fin N → Fin N → ℂ => Matrix.det (fun i j => b i j + a i j * x i j)
      let Q := Real.log (∫ x, ‖p x‖ ^ 4 ∂μ) - 2 * Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) + Real.log 8
      0 < (∫ x, ‖p x‖ ^ 2 ∂μ) →
      Integrable (fun x => Real.log ‖p x‖) μ ∧
      0 ≤ Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) / 2 - ∫ x, Real.log ‖p x‖ ∂μ ∧
      Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) / 2 - (∫ x, Real.log ‖p x‖ ∂μ) ≤
        Real.log 2 / 2 + Real.sqrt ((N : ℝ) * (Q / c)) + Q / c := by
  obtain ⟨c, hc, hRefined⟩ := gaussian_scalar_block_refined_jensen_gap
  refine ⟨c, hc, ?_⟩
  intro N hN laws _ b a
  dsimp only
  intro hPositive
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let ρ := Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin (N * 3) => gaussianReal 0 1))
  let ν := Measure.pi (fun _ : Fin N => stdGaussian (EuclideanSpace ℝ (Fin (N * 3))))
  let R := matchingComplexGaussianArray laws
  let T := gaussianRowGroupReadout N (N * 3)
  let P := complexGaussianDeterminantRowPolynomial laws b a
  let p := fun x : Fin N → Fin N → ℂ => Matrix.det (fun i j => b i j + a i j * x i j)
  let coeff := fun σ : Equiv.Perm (Fin N) => ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let features := complexGaussianDeterminantRowCoefficients laws b a
  have hR : MeasurePreserving R ρ μ := complex_gaussian_array_measurePreserving laws
  have hT : MeasurePreserving T ρ ν := gaussian_row_group_readout_measurePreserving N (N * 3)
  have hp : Measurable p := by fun_prop
  have hPoint (x : Fin N → Fin (N * 3) → ℝ) : P (T x) = p (R x) :=
    complex_gaussian_determinant_polynomial_eq_det laws b a (T x)
  have hP : Measurable P := gaussian_block_polynomial_measurable _ _ _ _
  have hMoment (m : ℕ) : (∫ x, ‖p x‖ ^ m ∂μ) = ∫ x, ‖P x‖ ^ m ∂ν := by
    calc
      _ = ∫ x, ‖p (R x)‖ ^ m ∂ρ :=
        (integral_comp_measurePreserving hR (hp.norm.pow_const m).aestronglyMeasurable).symm
      _ = ∫ x, ‖P (T x)‖ ^ m ∂ρ := integral_congr_ae
        (Filter.Eventually.of_forall (fun x => congrArg (fun z : ℂ => ‖z‖ ^ m) (hPoint x).symm))
      _ = _ := integral_comp_measurePreserving hT (hP.norm.pow_const m).aestronglyMeasurable
  obtain ⟨x₀, hx₀⟩ : ∃ x, P x ≠ 0 := by
    by_contra! hZero
    have hMeanZero : (∫ x, ‖P x‖ ^ 2 ∂ν) = 0 := by simp only [hZero, norm_zero, zero_pow (by omega : (2 : ℕ) ≠ 0), integral_zero]
    have hPos : 0 < ∫ x, ‖P x‖ ^ 2 ∂ν := by rw [← hMoment 2]; exact hPositive
    linarith
  have hLog : Integrable (fun x => Real.log ‖P x‖) ν :=
    (gaussian_scalar_multiaffine_log_bounds_C9 (fun _ : Fin N => N * 3) Finset.univ coeff features).2.1
  have hRawLog : Integrable (fun x => Real.log ‖p (R x)‖) ρ := by
    simpa only [Function.comp_def, hPoint] using hT.integrable_comp_of_integrable hLog
  have hTargetLog : Integrable (fun x => Real.log ‖p x‖) μ :=
    (hR.integrable_comp hp.norm.log.aestronglyMeasurable).mp hRawLog
  have hLogMean : (∫ x, Real.log ‖p x‖ ∂μ) = ∫ x, Real.log ‖P x‖ ∂ν := by
    calc
      _ = ∫ x, Real.log ‖p (R x)‖ ∂ρ :=
        (integral_comp_measurePreserving hR hp.norm.log.aestronglyMeasurable).symm
      _ = ∫ x, Real.log ‖P (T x)‖ ∂ρ := integral_congr_ae
        (Filter.Eventually.of_forall (fun x => congrArg (fun z : ℂ => Real.log ‖z‖) (hPoint x).symm))
      _ = _ := integral_comp_measurePreserving hT hP.norm.log.aestronglyMeasurable
  have h := hRefined N hN (fun _ => N * 3) (Equiv.Perm (Fin N)) Finset.univ
    coeff features x₀ hx₀
  change 0 ≤ Real.log (∫ x, ‖P x‖ ^ 2 ∂ν) / 2 - (∫ x, Real.log ‖P x‖ ∂ν) ∧
    Real.log (∫ x, ‖P x‖ ^ 2 ∂ν) / 2 - (∫ x, Real.log ‖P x‖ ∂ν) ≤
      Real.log 2 / 2 + Real.sqrt ((N : ℝ) *
        ((Real.log (∫ x, ‖P x‖ ^ 4 ∂ν) - 2 * Real.log (∫ x, ‖P x‖ ^ 2 ∂ν) + Real.log 8) / c)) +
      (Real.log (∫ x, ‖P x‖ ^ 4 ∂ν) - 2 * Real.log (∫ x, ‖P x‖ ^ 2 ∂ν) + Real.log 8) / c at h
  rw [← hMoment 2, ← hMoment 4, ← hLogMean] at h
  exact ⟨hTargetLog, h.1, h.2⟩

end PeriodicBands
