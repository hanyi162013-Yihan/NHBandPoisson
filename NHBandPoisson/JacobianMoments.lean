module

public import NHBandPoisson.KacRice
public import NHBandPoisson.RegressionMoments
public import NHBandPoisson.DeterminantMoment

/-! Apply the row-moment formula to the conditional eigenpair Jacobian. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal ComplexConjugate Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Coefficients of one entry of the conditional residual Jacobian. -/
noncomputable def jacobianRowCoefficients (i : Site W ℓ) (x : BandVector W ℓ)
    (r c : Site W ℓ) (j : RowSupport r) : ℂ :=
  if c = i then 0 else
    if h : Adjacent r.1 c.1 then
      gaussianResidualCoefficients (rowCoefficients (pinnedVector i x) r) ⟨c, h⟩ j
    else 0

/-- Deterministic mean of one entry of the conditional residual Jacobian. -/
noncomputable def jacobianRowMean (i : Site W ℓ) (x : BandVector W ℓ)
    (r c : Site W ℓ) : ℂ :=
  if c = i then -pinnedVector i x r else
    (if h : Adjacent r.1 c.1 then
      gaussianRowLift (rowCoefficients (pinnedVector i x) r) (x i * pinnedVector i x r) ⟨c, h⟩
    else 0) - (if r = c then x i else 0)

theorem conditioned_pinnedResidualJacobianMatrix_apply (i : Site W ℓ) (x : BandVector W ℓ)
    (y : BandRows W ℓ) (r c : Site W ℓ) :
    pinnedResidualJacobianMatrix
        (conditionedMatrix (pinnedVector i x) (x i • pinnedVector i x) y) i x r c =
      gaussianRowAction (jacobianRowCoefficients i x r c) (y r) + jacobianRowMean i x r c := by
  rw [pinnedResidualJacobianMatrix_apply]
  by_cases hci : c = i
  · simp [jacobianRowCoefficients, jacobianRowMean, hci, gaussianRowAction]
  · by_cases hrc : Adjacent r.1 c.1
    · have hc : jacobianRowCoefficients i x r c =
          gaussianResidualCoefficients (rowCoefficients (pinnedVector i x) r) ⟨c, hrc⟩ := by
        funext j
        simp [jacobianRowCoefficients, hci, hrc]
      simp only [hc, jacobianRowMean, hci, ite_false, hrc, dite_eq_left,
        conditionedMatrix, matrixFromRows_apply, restoreRows, residualRows, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, gaussianRowResidual_eq_action]
      ring
    · simp [jacobianRowCoefficients, jacobianRowMean, hci, hrc, conditionedMatrix,
        matrixFromRows_apply, gaussianRowAction]

/-- Conditional Gaussian second moments of the pinned Jacobian rows. -/
noncomputable def jacobianRowSecondMoment (i : Site W ℓ) (x : BandVector W ℓ)
    (r : Site W ℓ) : Matrix (Site W ℓ) (Site W ℓ) ℂ :=
  Matrix.of fun c d ↦ (2 * ((((6 * (W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : ℂ)) *
      (∑ j : RowSupport r, jacobianRowCoefficients i x r c j * conj (jacobianRowCoefficients i x r d j)) +
    jacobianRowMean i x r c * conj (jacobianRowMean i x r d)

private noncomputable def affineJacobianRow (i : Site W ℓ) (x : BandVector W ℓ)
    (r : Site W ℓ) (y : RowSupport r → ℂ) (c : Site W ℓ) : ℂ :=
  gaussianRowAction (jacobianRowCoefficients i x r c) y + jacobianRowMean i x r c

private theorem pinnedResidualJacobianMatrix_eq_affineRows (i : Site W ℓ) (x : BandVector W ℓ)
    (y : BandRows W ℓ) :
    pinnedResidualJacobianMatrix (conditionedMatrix (pinnedVector i x) (x i • pinnedVector i x) y) i x =
      Matrix.of (fun r ↦ affineJacobianRow i x r (y r)) := by
  ext r c
  exact conditioned_pinnedResidualJacobianMatrix_apply i x y r c

private theorem affineJacobianRow_pair_integrable (i : Site W ℓ) (x : BandVector W ℓ)
    (r c d : Site W ℓ) :
    Integrable (fun y ↦ affineJacobianRow i x r y c * conj (affineJacobianRow i x r y d))
      (Measure.pi fun _ : RowSupport r ↦ circularGaussian ((6 * (W : ℝ≥0))⁻¹)) :=
  integrable_gaussianRowAffine_mul_conj _ _ _ _ _

/-- The squared Jacobian expectation is the mixed determinant of these row moments. -/
theorem integral_pinnedResidualJacobian_eq_determinantMoment (i : Site W ℓ) (x : BandVector W ℓ) :
    (∫ y, ((‖(pinnedResidualJacobianMatrix
        (conditionedMatrix (pinnedVector i x) (x i • pinnedVector i x) y) i x).det‖ ^ 2 : ℝ) : ℂ)
        ∂rowsLaw W ℓ) =
      determinantMoment (jacobianRowSecondMoment i x) := by
  let σ := (6 * (W : ℝ≥0))⁻¹
  simp_rw [pinnedResidualJacobianMatrix_eq_affineRows]
  unfold rowsLaw
  simp_rw [entryLaw_eq_circularGaussian]
  rw [integral_norm_det_sq_eq_determinantMoment
    (fun r ↦ Measure.pi (fun _ : RowSupport r ↦ circularGaussian σ)) (affineJacobianRow i x)
    (affineJacobianRow_pair_integrable i x)]
  unfold jacobianRowSecondMoment
  simp only [affineJacobianRow, integral_gaussianRowAffine_mul_conj, Complex.ofReal_mul,
    Complex.ofReal_ofNat, σ]

theorem integrable_pinnedResidualJacobian_norm_sq (i : Site W ℓ) (x : BandVector W ℓ) :
    Integrable (fun y ↦ ‖(pinnedResidualJacobianMatrix
      (conditionedMatrix (pinnedVector i x) (x i • pinnedVector i x) y) i x).det‖ ^ 2)
      (rowsLaw W ℓ) := by
  simp_rw [pinnedResidualJacobianMatrix_eq_affineRows]
  unfold rowsLaw
  simp_rw [entryLaw_eq_circularGaussian]
  exact integrable_norm_det_sq_of_integrable_rowMoments _ (affineJacobianRow i x)
    (affineJacobianRow_pair_integrable i x)

/-- The exact finite nonnegative factor in the Kac–Rice integral. -/
theorem expectedPinnedSquaredJacobian_eq_determinantMoment (i : Site W ℓ) (x : BandVector W ℓ) :
    expectedPinnedSquaredJacobian i x = ENNReal.ofReal (determinantMoment (jacobianRowSecondMoment i x)).re := by
  have he := integral_pinnedResidualJacobian_eq_determinantMoment i x
  rw [integral_complex_ofReal] at he
  unfold expectedPinnedSquaredJacobian
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pinnedResidualJacobian_norm_sq i x)
    (ae_of_all _ (fun _ ↦ sq_nonneg _))]
  exact congrArg ENNReal.ofReal (congrArg Complex.re he)

end NHBandPoisson
