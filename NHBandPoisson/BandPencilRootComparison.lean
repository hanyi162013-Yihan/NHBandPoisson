module

public import NHBandPoisson.BandMatrixPencil
public import NHBandPoisson.GaussianPencilRootCount

/-! The physical-to-pencil root comparison for a Gaussian band-matrix
row with a fixed exterior. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix BigOperators ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J]

/-- How the mean row imposed at the pin contributes to the determinant. -/
noncomputable def bandPencilPinCoefficient (A : BandMatrix W ℓ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (b : J → ℂ) (w : ℂ) : ℂ :=
  (∑ j, rowDetCoefficient A i e w j * conj (b j)) / ((∑ j, ‖b j‖ ^ 2 : ℝ) : ℂ)

noncomputable def bandPencilRegressedCoefficients (A : BandMatrix W ℓ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (b : J → ℂ) (w : ℂ) (j : J) : ℂ :=
  rowDetCoefficient A i e w j - bandPencilPinCoefficient A i e b w * b j

noncomputable def bandPencilRegressedMean (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (b : J → ℂ) (z w : ℂ) : ℂ :=
  (shiftedDetPolynomial A).eval w + z * bandPencilPinCoefficient A i e b w

theorem analyticOnNhd_bandPencilPinCoefficient (A : BandMatrix W ℓ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (b : J → ℂ) :
    AnalyticOnNhd ℂ (bandPencilPinCoefficient A i e b) univ := by
  intro w hw
  unfold bandPencilPinCoefficient

  simp only [div_eq_mul_inv]
  exact (Finset.analyticAt_fun_sum _ fun j _ ↦
    (analyticOnNhd_rowDetCoefficient A i e j w hw).mul analyticAt_const).mul analyticAt_const

theorem analyticOnNhd_bandPencilRegressedCoefficients (A : BandMatrix W ℓ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (b : J → ℂ) (j : J) :
    AnalyticOnNhd ℂ (fun w ↦ bandPencilRegressedCoefficients A i e b w j) univ := by
  intro w hw
  exact (analyticOnNhd_rowDetCoefficient A i e j w hw).sub
    ((analyticOnNhd_bandPencilPinCoefficient A i e b w hw).mul analyticAt_const)

theorem analyticOnNhd_bandPencilRegressedMean (A : BandMatrix W ℓ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (b : J → ℂ) (z : ℂ) :
    AnalyticOnNhd ℂ (bandPencilRegressedMean A i e b z) univ := by
  intro w hw
  exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (shiftedDetPolynomial A) w hw).add
    (analyticAt_const.mul (analyticOnNhd_bandPencilPinCoefficient A i e b w hw))

theorem bandPencilValue_atAction (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (b x : J → ℂ) (c z w : ℂ) :
    bandPencilValue A i e c (gaussianRowAtAction b (c*z) x) w =
      gaussianRowAction (bandPencilRegressedCoefficients A i e b w) x +
        c * bandPencilRegressedMean A i e b z w := by
  unfold bandPencilValue
  rw [gaussianRowAction_atAction]
  change gaussianRowAction (bandPencilRegressedCoefficients A i e b w) x +
    bandPencilPinCoefficient A i e b w*(c*z) + c*(shiftedDetPolynomial A).eval w = _
  unfold bandPencilRegressedMean
  ring

/-- Count simple determinant roots in the disk on which the selected
regressed coefficient is nonzero. -/
noncomputable def bandPencilRegularRootCount (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (b : J → ℂ) (j : J) (u : ℂ) (r : ℝ)
    (p : ℂ × (J → ℂ)) : ℝ≥0∞ :=
  guardedAffineRootCount (rowDetCoefficient A i e) (fun w ↦ (shiftedDetPolynomial A).eval w)
    (fun w ↦ bandPencilRegressedCoefficients A i e b w j) p.1 u r p.2

theorem measurable_bandPencilRegularRootCount (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (b : J → ℂ) (j : J) (u : ℂ) (r : ℝ) :
    Measurable (bandPencilRegularRootCount A i e b j u r) := by
  exact measurable_guardedAffineRootCount_joint _ _ _ (analyticOnNhd_rowDetCoefficient A i e)
    (AnalyticOnNhd.eval_polynomial (shiftedDetPolynomial A))
    (continuousOn_univ.mp (analyticOnNhd_bandPencilRegressedCoefficients A i e b j).continuousOn) u r

theorem bandPencilRegularRootCount_atAction (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (b x : J → ℂ) (j : J) (u z : ℂ) (r : ℝ) (c : ℂ) :
    bandPencilRegularRootCount A i e b j u r (c,gaussianRowAtAction b (c*z) x) =
      gaussianAffineRegularRootCount (bandPencilRegressedCoefficients A i e b)
        (bandPencilRegressedMean A i e b z) c u r j x := by
  have hValue : bandPencilValue A i e c (gaussianRowAtAction b (c*z) x) =
      fun w ↦ gaussianRowAction (bandPencilRegressedCoefficients A i e b w) x +
        c * bandPencilRegressedMean A i e b z w :=
    funext (bandPencilValue_atAction A i e b x c z)
  have hDer (w : ℂ) :
      gaussianRowAction (fun k ↦ deriv (fun v ↦ rowDetCoefficient A i e v k) w)
          (gaussianRowAtAction b (c*z) x) + c * deriv (fun v ↦ (shiftedDetPolynomial A).eval v) w =
        gaussianRowAction (fun k ↦ deriv (fun v ↦ bandPencilRegressedCoefficients A i e b v k) w) x +
          c * deriv (bandPencilRegressedMean A i e b z) w := by
    rw [← deriv_affineGaussianValue (rowDetCoefficient A i e)
      (fun v ↦ (shiftedDetPolynomial A).eval v) c _ w
      (fun k ↦ analyticOnNhd_rowDetCoefficient A i e k w (mem_univ _))
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (shiftedDetPolynomial A) w (mem_univ _)),
      ← deriv_affineGaussianValue (bandPencilRegressedCoefficients A i e b)
        (bandPencilRegressedMean A i e b z) c x w
        (fun k ↦ analyticOnNhd_bandPencilRegressedCoefficients A i e b k w (mem_univ _))
        (analyticOnNhd_bandPencilRegressedMean A i e b z w (mem_univ _))]
    exact congrArg (fun f : ℂ → ℂ ↦ deriv f w) hValue
  unfold bandPencilRegularRootCount gaussianAffineRegularRootCount guardedAffineRootCount
  apply congrArg (fun S : Set ℂ ↦ (↑S.encard : ℝ≥0∞))
  ext w
  change (w ∈ Metric.ball u r ∧ _ ≠ 0 ∧ bandPencilValue A i e c
    (gaussianRowAtAction b (c*z) x) w = 0 ∧ _ ≠ 0) ↔ _
  rw [hDer, congrFun hValue w]
  rfl

variable [DecidableEq J]

/-- The Gaussian gate compares the conditional physical determinant count
to the sampled pencil count in the same disk. -/
theorem bandPencil_controls_physical_regularRootCount {σ : ℝ≥0} (hσ : 0 < σ)
    (A : BandMatrix W ℓ) (i : Site W ℓ) (e : J ↪ Site W ℓ)
    (b : J → ℂ) (hb : ∃ k, b k ≠ 0) (j : J) (u z : ℂ) (r : ℝ) :
    let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
    ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / (2 * (gaussianRowActionVariance σ b : ℝ)))) *
      (∫⁻ x, bandPencilRegularRootCount A i e b j u r (1,gaussianRowAtAction b z x) ∂μ) ≤
      4 * ∫⁻ q, bandPencilRegularRootCount A i e b j u r (gaussianPencilRow b z q) ∂μ.prod μ :=
  gaussianPencil_controls_expected_regularRootCount hσ b hb z _ _
    (analyticOnNhd_bandPencilRegressedCoefficients A i e b)
    (analyticOnNhd_bandPencilRegressedMean A i e b z) u r j
    (measurable_bandPencilRegularRootCount A i e b j u r)
    (fun c x ↦ bandPencilRegularRootCount_atAction A i e b x j u z r c)

end NHBandPoisson
