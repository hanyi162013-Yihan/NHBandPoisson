module

public import NHBandPoisson.OpenAlignedMoments

/-! The scaled moment determinant is the exact open eigenline Jacobian. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem ofReal_openAffine_determinantMoment_eq_jacobian (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ j, 0 < μ j) :
    ENNReal.ofReal (determinantMoment (openRightAffineRowMoment (alignedVector a μ) z (b,a))).re =
      ENNReal.ofReal (μ b) * expectedOpenInvariantJacobian z (alignedVector a μ) := by
  let v := alignedVector a μ
  let i : Site W ℓ := (b,a)
  rw [← lintegral_openRightSpectralColumn_eq_moment]
  let Y (A : BandMatrix W ℓ) := openKernelFullResidual v (shiftedBandMatrix A z)
  have hY := ae_openKernelFullResidual_mulVec_eq_zero z v (fun b ↦ by
    rw [show v=alignedVector a μ from rfl,blockMass_alignedVector a μ b (hμ b).le]
    exact hμ b)
  have hV : ‖v i‖^2=μ b := by
    simp [v,i,alignedVector,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt (hμ _).le]
  have hV' : v i≠0 := by
    intro h
    simp [h] at hV
    exact (hμ b).ne' hV.symm
  have hMeas : Measurable (fun A : BandMatrix W ℓ ↦ ENNReal.ofReal (‖(Y A).charpoly.coeff 1‖^2)) :=
    ENNReal.measurable_ofReal.comp (((continuous_charpoly_coeff 1).comp
      ((continuous_openKernelFullResidual v).comp (continuous_shiftedBandMatrix z))).norm.pow 2).measurable
  change (∫⁻ A, ENNReal.ofReal (‖((Y A).updateCol i v).det‖^2) ∂openMatrixLaw W ℓ)=
    ENNReal.ofReal (μ b)*
      ∫⁻ A, ENNReal.ofReal (‖(Y A).charpoly.coeff 1‖^2) ∂openMatrixLaw W ℓ
  rw [← lintegral_const_mul _ hMeas]
  apply lintegral_congr_ae
  filter_upwards [hY] with A hA
  rw [norm_det_updateCol_kernel_eq (Y A) i v hV' hA,mul_pow,hV,ENNReal.ofReal_mul (hμ _).le]

theorem ofReal_openScaled_determinantMoment_eq_jacobian (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ j, 0 < μ j) (hb : μ b = 1) :
    ENNReal.ofReal (determinantMoment (openScaledAlignedMoments b a z μ)).re =
      ENNReal.ofReal (∏ j, μ j) * expectedOpenInvariantJacobian z (alignedVector a μ) := by
  rw [determinantMoment_openScaledAlignedMoments b a z μ (fun j ↦ (hμ j).le),Complex.re_ofReal_mul,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ (hμ j).le),
    ofReal_openAffine_determinantMoment_eq_jacobian b a z μ hμ,hb,ENNReal.ofReal_one,one_mul]

end NHBandPoisson
