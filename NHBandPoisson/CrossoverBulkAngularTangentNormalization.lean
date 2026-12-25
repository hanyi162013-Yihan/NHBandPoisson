module

public import NHBandPoisson.CrossoverSpatialAngularTangentNormalization

/-! Gaussian units for the bulk angular defect estimates. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

theorem crossoverBulkAngularTangentVolume_eq_gaussianVolume (k l W : ℕ)
    {δ q : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hq : 0≤q) (hq₁ : q≤1-δ) (hW : 0<W) :
    ENNReal.ofReal (ginibreFlatCompactVolumeConstant (k+1))^l *
      (∫⁻ y : Fin l→ℝ,ginibreScalarTangentFreeWeight q (W:ℝ) y)^
        (Fintype.card (GinibreHermitianComponent (k+1))) =
      ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) l q (W:ℝ)) := by
  let d := (k+1)*(k+1)
  let T := ginibreTangentFourierDeterminant l q
  let A := ginibreFlatCompactVolumeConstant (k+1)
  let v := Real.sqrt (2*Real.pi/(W:ℝ))
  have hW' : 0 < (W:ℝ) := Nat.cast_pos.mpr hW
  have hT : 0 < T := ginibreTangentFourierDeterminant_pos hq hδ hδ₁ hq₁ l
  have hA : 0 < A := Real.exp_pos _
  have hv : 0 < v := by unfold v; positivity
  have hL : 0 < (l+1:ℝ) := by positivity
  have hS : 0 < Real.sqrt (T/(l+1:ℝ)) := Real.sqrt_pos_of_pos (div_pos hT hL)
  rw [← ginibreScalarTangentPartition_eq_lintegral_free,
    ginibreScalarTangentPartition_eq_pinnedDet hq hδ hδ₁ hq₁ hW',
    det_ginibrePinnedTangentHessian, card_ginibreHermitianComponent]
  change ENNReal.ofReal A^l * ENNReal.ofReal ((Real.sqrt (T/(l+1:ℝ)))⁻¹*v^l)^d = _
  rw [← ENNReal.ofReal_pow hA.le, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold ginibreAngularGaussianVolume
  rw [re_det_ginibreAngularHessianNonconstant_eq_tangentFourierDeterminant]
  simp only [Nat.cast_succ]
  change A^l*((Real.sqrt (T/(l+1:ℝ)))⁻¹*v^l)^d =
    T^(-(((k+1:ℝ)^2)/2))*(l+1:ℝ)^(((k+1:ℝ)^2)/2)*
      (A*(2*Real.pi/(W:ℝ))^(((k+1:ℝ)^2)/2))^l
  have hDim : (d:ℝ) = (k+1:ℝ)^2 := by unfold d; push_cast; ring
  have hLeft : 0 < A^l*((Real.sqrt (T/(l+1:ℝ)))⁻¹*v^l)^d := by positivity
  have hRight : 0 < T^(-(((k+1:ℝ)^2)/2))*(l+1:ℝ)^(((k+1:ℝ)^2)/2)*
      (A*(2*Real.pi/(W:ℝ))^(((k+1:ℝ)^2)/2))^l := by positivity
  apply Real.log_injOn_pos hLeft hRight
  rw [Real.log_mul (by positivity : A^l ≠ 0) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (inv_ne_zero hS.ne') (pow_ne_zero _ hv.ne'), Real.log_inv, Real.log_sqrt,
    Real.log_div hT.ne' hL.ne', Real.log_pow,
    Real.log_mul (by positivity : T^(-(((k+1:ℝ)^2)/2))*(l+1:ℝ)^(((k+1:ℝ)^2)/2) ≠ 0) (by positivity),
    Real.log_mul (by positivity : T^(-(((k+1:ℝ)^2)/2)) ≠ 0) (by positivity),
    Real.log_rpow hT, Real.log_rpow hL, Real.log_pow, Real.log_mul hA.ne' (by positivity),
    Real.log_rpow (by positivity : 0 < 2*Real.pi/(W:ℝ)), hDim]
  · unfold v
    rw [Real.log_sqrt (by positivity)]
    ring
  · exact div_nonneg hT.le hL.le

end NHBandPoisson
