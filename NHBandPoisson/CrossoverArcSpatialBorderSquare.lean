module

public import NHBandPoisson.CrossoverArcSchurFixedFrame
public import NHBandPoisson.CrossoverRankOneSpatialCofactorMoment

/-! The spatial border product is estimated by two positive,
explicit conditional determinant moments. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m)≃Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q

theorem measurable_crossoverRankOneSpatialBorder_fixedFrame
    (a z : R→ℂ) (u : U) (c : R→ℂ) :
    Measurable (crossoverRankOneSpatialBorder d q a z u c) := by
  let T (X : Matrix R R ℂ) := (((X-Matrix.diagonal z)*u.val).updateCol (Sum.inl 0) c).det
  have hA : Continuous (fun X : Matrix R R ℂ ↦ (X-Matrix.diagonal z)*u.val) :=
    (continuous_id.sub continuous_const).matrix_mul continuous_const
  have hT : Continuous T := (hA.matrix_updateCol (Sum.inl 0) continuous_const).matrix_det
  have hX := measurable_crossoverRankOneSpatialRegressedMatrix_fixedFrame d q a u
  exact hT.measurable.comp hX

def crossoverArcSpatialBorderSquaredMoment
    (σ : ℝ≥0) (a z : R→ℂ) (u : U) (c : R→ℂ) : ℝ≥0∞ :=
  let μ := crossoverRankOneSpatialBorderMean d q a z u c
  ENNReal.ofReal (determinantMoment (crossoverRankOneBorderMixedRowMoment d q σ u μ μ)).re

theorem lintegral_crossoverRankOneSpatialBorder_norm_sq
    (σ : ℝ≥0) (a z : R→ℂ) (u : U) (c : R→ℂ) :
    (∫⁻ x : Y,ENNReal.ofReal (‖crossoverRankOneSpatialBorder d q a z u c x‖^2)
      ∂schurFlagRegressionSampleLaw S q σ)=
      crossoverArcSpatialBorderSquaredMoment d q σ a z u c := by
  let μ (i : R) := Measure.pi (fun _ : Fin 1⊕SchurFlagFreeLabel S q i ↦ circularGaussian σ)
  let A (i j : R) := crossoverRankOneAffineBorderRowCoefficients d q u i j
  let b := crossoverRankOneSpatialBorderMean d q a z u c
  let r (i : R) (x : (Fin 1⊕SchurFlagFreeLabel S q i)→ℂ) (j : R) :=
    gaussianRowAction (A i j) x+b i j
  have hRow (i j p : R) : Integrable (fun x ↦ r i x j * conj (r i x p)) (μ i) :=
    integrable_gaussianRowAffine_mul_conj σ (A i j) (A i p) (b i j) (b i p)
  have hInt : Integrable (fun x : Y ↦ ‖crossoverRankOneSpatialBorder d q a z u c x‖^2)
      (schurFlagRegressionSampleLaw S q σ) := by
    simp only [crossoverRankOneSpatialBorder_eq_rowDet]
    exact integrable_norm_det_sq_of_integrable_rowMoments μ r hRow
  have he := integral_crossoverRankOneSpatialBorder_mul_conj d q σ a z z u c c
  simp only [Complex.mul_conj',← Complex.ofReal_pow] at he
  rw [integral_complex_ofReal] at he
  have hRe := congrArg Complex.re he
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ sq_nonneg _)]
  unfold crossoverArcSpatialBorderSquaredMoment
  exact congrArg ENNReal.ofReal hRe

set_option maxHeartbeats 1800000 in
theorem lintegral_crossoverArcSpatialBorder_norm_product_le
    (σ : ℝ≥0) (a z : R→ℂ) (u : U) (b c : R→ℂ) (t : ℝ≥0∞) :
    (∫⁻ x : Y,t*ENNReal.ofReal
      (‖crossoverRankOneSpatialBorder d q a z u b x‖*‖crossoverRankOneSpatialBorder d q a z u c x‖)
      ∂schurFlagRegressionSampleLaw S q σ)≤
      t*((crossoverArcSpatialBorderSquaredMoment d q σ a z u b)^(1/2:ℝ)*
        (crossoverArcSpatialBorderSquaredMoment d q σ a z u c)^(1/2:ℝ)) := by
  let μ := schurFlagRegressionSampleLaw S q σ
  let H (v : R→ℂ) (x : Y) := ENNReal.ofReal ‖crossoverRankOneSpatialBorder d q a z u v x‖
  have hH (v : R→ℂ) : Measurable (H v) :=
    (measurable_crossoverRankOneSpatialBorder_fixedFrame d q a z u v).norm.ennreal_ofReal
  have h₂ : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hP := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h₂ (hH b).aemeasurable (hH c).aemeasurable
  have hSq (v : R→ℂ) : (∫⁻ x,(H v x)^(2:ℝ) ∂μ)=
      crossoverArcSpatialBorderSquaredMoment d q σ a z u v := by
    simp only [H,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0:ℝ)≤2),
      Real.rpow_two]
    exact lintegral_crossoverRankOneSpatialBorder_norm_sq d q σ a z u v
  rw [hSq b,hSq c] at hP
  simp only [ENNReal.ofReal_mul (norm_nonneg _)]
  change (∫⁻ x,t*(H b x*H c x) ∂μ)≤_
  have hMeas : Measurable (fun x ↦ H b x*H c x) := (hH b).mul (hH c)
  rw [lintegral_const_mul _ hMeas]
  exact mul_le_mul' le_rfl hP

end NHBandPoisson
