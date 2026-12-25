module

public import NHBandPoisson.GaussianPrecisionDensity
public import NHBandPoisson.DiagonalDensity

/-! The Gaussian Lebesgue integral carries the inverse square root
of the determinant of the real precision matrix. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal MatrixOrder

namespace NHBandPoisson

theorem lintegral_exp_neg_gaussianQuadratic {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} (hH : H.PosDef) {W : ℝ} (hW : 0<W) :
    (∫⁻ x : I → ℝ, ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ H *ᵥ x)/2))) =
      ENNReal.ofReal ((Real.sqrt H.det)⁻¹*(Real.sqrt (2*Real.pi/W))^(Fintype.card I)) := by
  let A := CFC.sqrt H
  let f (x : I → ℝ) := ENNReal.ofReal (Real.exp (-W*(∑ i, x i^2)/2))
  let g (t : ℝ) := ENNReal.ofReal (Real.exp (-(W/2)*t^2))
  have hAS : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hA : A.PosDef := hAS.posDef_iff_det_ne_zero.mpr
    ((isUnit_iff_ne_zero.mp) ((Matrix.isUnit_iff_isUnit_det _).mp
      ((CFC.isUnit_sqrt_iff H hH.posSemidef.nonneg).mpr hH.isUnit)))
  have hSym : Aᵀ=A := Matrix.isHermitian_iff_isSymm.mp hAS.isHermitian
  have hAA : A*A=H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hDet : A.det=Real.sqrt H.det := by
    rw [← hAA,Matrix.det_mul,← pow_two,Real.sqrt_sq hA.det_pos.le]
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hPres : MeasurePreserving (fun x : I → ℝ ↦ A *ᵥ x) volume
      (ENNReal.ofReal (Real.sqrt H.det)⁻¹ • volume) := by
    refine ⟨(Matrix.toLin' A).continuous_of_finiteDimensional.measurable,?_⟩
    change Measure.map (Matrix.toLin' A) volume=_
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hA.det_pos.ne',
      abs_of_nonneg (inv_nonneg.mpr hA.det_pos.le),hDet]
  have hQuad (x : I → ℝ) : (∑ i, (A *ᵥ x) i^2)=x ⬝ᵥ H *ᵥ x := by
    simp only [pow_two]
    change (A *ᵥ x) ⬝ᵥ (A *ᵥ x)=_
    rw [← Matrix.dotProduct_transpose_mulVec A x (A *ᵥ x),Matrix.mulVec_mulVec,hSym,hAA]
  have hF (x : I → ℝ) : f x=∏ i, g (x i) := by
    unfold f g
    have he : -W*(∑ i, x i^2)/2=∑ i, -(W/2)*x i^2 := by rw [← Finset.mul_sum]; ring
    rw [he,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
  have hG : (∫⁻ t, g t)=ENNReal.ofReal (Real.sqrt (2*Real.pi/W)) := by
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (half_pos hW))
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _),integral_gaussian]
    congr 2
    ring
  have hV : (∫⁻ x, f x)= (ENNReal.ofReal (Real.sqrt (2*Real.pi/W)))^(Fintype.card I) := by
    simp_rw [hF,lintegral_pi_prod (fun _ : I ↦ g) (fun _ ↦ hg),hG,Finset.prod_const,
      Finset.card_univ]
  calc
    _ = ∫⁻ x : I → ℝ, f (A *ᵥ x) := by simp only [f,hQuad]
    _ = ∫⁻ x, f x ∂(ENNReal.ofReal (Real.sqrt H.det)⁻¹ • (volume : Measure (I → ℝ))) :=
      hPres.lintegral_comp hf
    _ = _ := by
      rw [lintegral_smul_measure,smul_eq_mul,hV,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]

end NHBandPoisson
