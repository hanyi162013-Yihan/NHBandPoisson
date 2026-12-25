module

public import NHBandPoisson.GaussianProperComplexDensity
public import NHBandPoisson.CrossoverGaussianRowPathProjection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Complex shear changes of variables act on Euclidean volume by
the squared modulus of the complex determinant. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

theorem det_gaussianComplexMatrixRealification {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) : (gaussianComplexMatrixRealification A).det=Complex.normSq A.det := by
  rw [gaussianComplexMatrixRealification_eq_realCovariance,det_realCovarianceOfComplexGram_one]

theorem map_gaussianMatrixReadout_realification_volume {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.det≠0) :
    (volume:Measure (EuclideanSpace ℝ (I×Fin 2))).map
      (gaussianMatrixReadout (gaussianComplexMatrixRealification A))=
        ENNReal.ofReal (Complex.normSq A.det)⁻¹ • volume := by
  let B := gaussianComplexMatrixRealification A
  let X := (I×Fin 2)→ℝ
  let E := EuclideanSpace ℝ (I×Fin 2)
  let U : X→E := WithLp.toLp 2
  let T : X→X := Matrix.toLin' B
  let F : E→E := gaussianMatrixReadout B
  have hU : MeasurePreserving U (volume:Measure X) (volume:Measure E) := PiLp.volume_preserving_toLp _
  have hT : Measurable T := (Matrix.toLin' B).continuous_of_finiteDimensional.measurable
  have hF : Measurable F := (continuous_gaussianMatrixReadout_joint.comp
    (continuous_const.prodMk continuous_id : Continuous (fun x : E ↦ (B,x)))).measurable
  have hDet : 0<B.det := by
    change 0<(gaussianComplexMatrixRealification A).det
    rw [det_gaussianComplexMatrixRealification]
    exact Complex.normSq_pos.mpr hA
  have hEq : F ∘ U=U ∘ T := by
    funext p
    apply PiLp.ext
    intro i
    change gaussianMatrixReadout B (WithLp.toLp 2 p) i=(B *ᵥ p) i
    rw [gaussianMatrixReadout_eval]
  change (volume:Measure E).map F=ENNReal.ofReal (Complex.normSq A.det)⁻¹ • volume
  rw [← hU.map_eq,Measure.map_map hF hU.measurable,hEq,← Measure.map_map hU.measurable hT]
  change ((volume:Measure X).map (Matrix.toLin' B)).map U=
    ENNReal.ofReal (Complex.normSq A.det)⁻¹ • (volume:Measure X).map U
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hDet.ne',Measure.map_smul _ hU.measurable.aemeasurable,
    hU.map_eq,abs_of_nonneg (inv_nonneg.mpr hDet.le)]
  rw [show B.det=Complex.normSq A.det from det_gaussianComplexMatrixRealification A]

end NHBandPoisson
