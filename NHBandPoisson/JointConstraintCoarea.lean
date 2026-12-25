module

public import NHBandPoisson.JointConstraintKernel
public import NHBandPoisson.ComplexKernelGaussianShift

/-! The pivot Jacobian in the square chart becomes the coarea divisor
of the two line constraints when the free Gaussian integral is performed. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal Matrix ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

theorem jointConstraintGraph_gram_eq_split (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ) :
    let B := jointConstraintGraphMatrix S hS l r
    let b := constraintKernelGraph (jointConstraintGraphCoefficients S hS l r)
    Bᴴ*B=bᴴ*b := by
  intro B b
  let e := jointSplitIndexEquiv S hS
  ext i j
  simp only [B,jointConstraintGraphMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
  exact e.symm.sum_comp (fun k ↦ star (b k i)*b k j)

theorem det_jointTrimmedConstraintGram_eq_graphVolume (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ)
    (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0) :
    let B := jointConstraintGraphMatrix S hS l r
    (jointTrimmedConstraintMatrix S l r*(jointTrimmedConstraintMatrix S l r)ᴴ).det.re=
      ‖LinearMap.det (jointPathPivotAction l r hl hr).toLinearMap‖^2*(Bᴴ*B).det.re := by
  intro B
  rw [jointConstraintGraph_gram_eq_split S hS l r]
  have h := congrArg Complex.re (det_jointTrimmedConstraintGram_eq_pivot_sq_mul_kernelGram S hS l r hl hr)
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h

set_option maxHeartbeats 1500000 in
theorem lintegral_jointKernelGaussian_coarea {σ : ℝ≥0} (hσ : 0<σ)
    (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ)
    (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0) (s : JointSupportedEntry S → ℂ)
    {F : (JointSupportedEntry S → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    let C := jointTrimmedConstraintMatrix S l r
    let B := jointConstraintGraphMatrix S hS l r
    let P := kernelCoordinateProjection B
    ENNReal.ofReal (C*Cᴴ).det.re *
      (∫⁻ x : JointOffPivotEntry S → ℂ,
        ENNReal.ofReal (Real.exp (-directionLengthSq (B*ᵥx+s)/(2*(σ:ℝ))))*F (B*ᵥx))=
      ENNReal.ofReal (‖LinearMap.det (jointPathPivotAction l r hl hr).toLinearMap‖^2) *
        (ENNReal.ofReal (Real.exp (-directionLengthSq (s-P*ᵥs)/(2*(σ:ℝ))))*
          (ENNReal.ofReal ((2*Real.pi*(σ:ℝ))^Fintype.card (JointOffPivotEntry S))*
            ∫⁻ x, F (P*ᵥ(x-s)) ∂Measure.pi (fun _ : JointSupportedEntry S ↦ circularGaussian σ))) := by
  intro C B P
  rw [det_jointTrimmedConstraintGram_eq_graphVolume S hS l r hl hr,
    ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
  have hB := jointConstraintGraph_gram_det_ne_zero S hS l r
  exact congrArg (fun t : ℝ≥0∞ ↦ ENNReal.ofReal
    (‖LinearMap.det (jointPathPivotAction l r hl hr).toLinearMap‖^2)*t)
    (lintegral_complexKernelGaussian_shift hσ B hB s hF)

end NHBandPoisson
