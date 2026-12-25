module

public import NHBandPoisson.GammaAdjugateNumerator
public import NHBandPoisson.SpectralRowReindex

/-! On regular eigenvalues the spectral mark is the adjacency-weighted
adjugate numerator divided by the square Jacobian. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem charpoly_coeff_one_shift (A : BandMatrix W ℓ) (z : ℂ) :
    (A-z • 1).charpoly.coeff 1=A.charpoly.derivative.eval z := by
  have he : z • (1 : BandMatrix W ℓ)=Matrix.scalar _ z := by
    apply Matrix.ext
    intro i j
    by_cases h : i=j <;> simp [Matrix.one_apply,Matrix.smul_apply,Matrix.scalar_apply,Matrix.diagonal_apply,h]
  rw [he,Matrix.charpoly_sub_scalar]
  rw [← show (((A.charpoly.comp (Polynomial.X+Polynomial.C z)).derivative).eval 0)=
    (A.charpoly.comp (Polynomial.X+Polynomial.C z)).coeff 1 by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp]
  rw [Polynomial.derivative_comp]
  simp [Polynomial.eval_mul,Polynomial.eval_comp]

theorem norm_spectralResidueProjector_eq_shiftedAdjugate (A : BandMatrix W ℓ) (z : ℂ)
    (i j : Site W ℓ) :
    ‖spectralResidueProjector A z i j‖=
      ‖(A-z • 1).adjugate i j‖/‖(A-z • 1).charpoly.coeff 1‖ := by
  let S : BandMatrix W ℓ := A-z • 1
  have he : z • (1 : BandMatrix W ℓ)-A=(-1:ℂ) • S := by
    apply Matrix.ext
    intro r c
    simp only [S,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,neg_one_mul]
    ring
  have hE : ‖(z • (1 : BandMatrix W ℓ)-A).adjugate i j‖=‖S.adjugate i j‖ := by
    rw [he,Matrix.adjugate_smul,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  unfold spectralResidueProjector
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_inv,hE,← charpoly_coeff_one_shift]
  exact mul_comm _ _

noncomputable def gammaAdjugateMark (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (A : BandMatrix W ℓ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (gammaAdjugateNumerator R (A-z • 1)/‖(A-z • 1).charpoly.coeff 1‖^2)

theorem measurable_gammaAdjugateMark (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] :
    Measurable (fun p : ℂ × BandMatrix W ℓ ↦ gammaAdjugateMark R p.2 p.1) := by
  let S (p : ℂ × BandMatrix W ℓ) := p.2-p.1 • (1 : BandMatrix W ℓ)
  have hS : Continuous S := continuous_snd.sub (continuous_fst.smul continuous_const)
  have hA := (continuous_gammaAdjugateNumerator R).comp hS
  have hD := (((continuous_charpoly_coeff 1).comp hS).norm).pow 2
  exact ENNReal.measurable_ofReal.comp (hA.measurable.div hD.measurable)

theorem boxTotalSpectralMark_eq_gammaAdjugateMark
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W) (A : BandMatrix W ℓ) (z : ℂ)
    (hz : A.charpoly.IsRoot z) (hM : ∀ i, (principalMinor (shiftedBandMatrix A z) i).det≠0) :
    boxTotalSpectralMark R A z=gammaAdjugateMark R A z := by
  unfold boxTotalSpectralMark gammaAdjugateMark
  simp_rw [gaussianRowSpectralMark_eq_columnProjectorMass R hW A z _ hz (hM _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  apply congrArg ENNReal.ofReal
  simp_rw [norm_spectralResidueProjector_eq_shiftedAdjugate,div_pow]
  unfold gammaAdjugateNumerator
  let t := ‖(A-z • 1).charpoly.coeff 1‖^2
  let u (i : Site W ℓ) (j : AdjacentRowColumns R i) := ‖(A-z • 1).adjugate j.val i‖^2
  have he (i : Site W ℓ) : (∑ j, u i j/t)=(∑ j, u i j)/t := (Finset.sum_div ..).symm
  rw [← Finset.sum_div]
  change (∑ i, ∑ j, u i j/t)/(3*W)=(∑ i, ∑ j, u i j)/(3*W)/t
  simp_rw [he]
  rw [← Finset.sum_div]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem ofReal_jacobianSq_mul_gammaAdjugateMark_le
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (A : BandMatrix W ℓ) (i : Site W ℓ) (x : BandVector W ℓ)
    (hEigen : A *ᵥ pinnedVector i x=x i • pinnedVector i x) :
    ENNReal.ofReal (‖(pinnedResidualJacobianMatrix A i x).det‖^2)*gammaAdjugateMark R A (x i) ≤
      ENNReal.ofReal (gammaAdjugateNumerator R (A-x i • 1)) := by
  rw [norm_det_pinnedResidualJacobian_eq_charpoly_coeff A i x hEigen]
  let S : BandMatrix W ℓ := A-x i • 1
  let t := ‖S.charpoly.coeff 1‖^2
  let v := gammaAdjugateNumerator R S
  change ENNReal.ofReal t*ENNReal.ofReal (v/t)≤ENNReal.ofReal v
  by_cases h : t=0
  · simp [h]
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← mul_div_assoc,mul_comm t v,mul_div_cancel_right₀ _ h]

end NHBandPoisson
