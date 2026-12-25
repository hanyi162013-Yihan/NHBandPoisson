module

public import NHBandPoisson.GammaAdjugateMark
public import NHBandPoisson.RingMassRatioBound
public import NHBandPoisson.MarkedPinnedRegressionBound

/-! The adjacency mark is estimated by the fixed-line overlap bound
times the exponential of the largest log-mass step. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem lintegral_gammaAdjugateNumerator_conditioned_le (hW : 0<W) (hℓ : 4≤ℓ)
    (z : ℂ) (hz : ‖z‖≤1) (v : BandVector W ℓ) (hv : ∀ j, v j≠0) :
    (∫⁻ y, ENNReal.ofReal (gammaAdjugateNumerator Adjacent (conditionedMatrix v (z • v) y-z • 1))
      ∂rowsLaw W ℓ)≤ENNReal.ofReal (4*Real.exp (maxRingLogMassIncrement v))*expectedInvariantJacobian z v := by
  let S (y : BandRows W ℓ) := conditionedMatrix v (z • v) y-z • (1 : BandMatrix W ℓ)
  let B := Real.exp (maxRingLogMassIncrement v)
  let F (y : BandRows W ℓ) := ENNReal.ofReal (inverseOverlapAdjugateNumerator (S y))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (continuous_inverseOverlapAdjugateNumerator.comp
      (((continuous_conditionedMatrix v).comp (continuous_const.prodMk continuous_id)).sub continuous_const)).measurable
  have hFV : (∫⁻ y, F y ∂rowsLaw W ℓ)=expectedInverseOverlapAdjugateNumerator z v := by
    unfold expectedInverseOverlapAdjugateNumerator
    rw [← rowsLaw_map_matrixFromRows, lintegral_map
      (measurable_inverseOverlapAdjugateNumerator_regression _ _) (measurable_matrixFromRows W ℓ)]
    apply lintegral_congr
    intro y
    unfold F S
    rw [matrixRegression_matrixFromRows]
  have hm := blockMass_pos_of_coords_ne_zero hW v hv
  have hPoint (y : BandRows W ℓ) :
      ENNReal.ofReal (gammaAdjugateNumerator Adjacent (S y))≤ENNReal.ofReal B*F y := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    let a : Site W ℓ := (⟨0,by omega⟩,⟨0,hW⟩)
    apply gammaAdjugateNumerator_le_of_massShare Adjacent (S y) v a (hv a)
    · unfold S
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,conditionedMatrix_mulVec _ _ hv,sub_self]
    · intro i
      rw [rowSupportMass_eq_neighborhoodMass hW (by omega)]
      exact neighborhoodMass_le_maxRingLogMassIncrement v hm i.1
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal B*F y ∂rowsLaw W ℓ := lintegral_mono hPoint
    _ = ENNReal.ofReal B*expectedInverseOverlapAdjugateNumerator z v := by rw [lintegral_const_mul _ hF,hFV]
    _ ≤ ENNReal.ofReal B*(4*expectedInvariantJacobian z v) :=
      mul_le_mul' le_rfl (expectedInverseOverlapAdjugateNumerator_le hW (by omega) z hz v hm)
    _ = _ := by
      rw [← mul_assoc,mul_comm (ENNReal.ofReal B),← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_mul (by norm_num)]

set_option maxHeartbeats 1000000 in
/-- Compare the adjacency-marked spectral intensity against the ordinary
eigenpair intensity with one extra increment weight. -/
theorem lintegral_gammaAdjugateMark_le (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) (hSupp : ∀ z, 1<‖z‖ → f z=0) :
    (∫⁻ A, ∑ j : Fin (Fintype.card (Site W ℓ)),
      gammaAdjugateMark Adjacent A (orderedEigenvalues A j)*f (orderedEigenvalues A j) ∂matrixLaw W ℓ)≤
    ∫⁻ p, ENNReal.ofReal (4*Real.exp (maxRingLogMassIncrement (pinnedVector i (pinnedCoordinates i p))))*f p.1
      ∂rightEigenpairCountingMeasure W ℓ := by
  let G (z : ℂ) (A : BandMatrix W ℓ) := gammaAdjugateNumerator Adjacent (A-z • 1)
  let F (x : BandVector W ℓ) := f (x i)
  let H (x : BandVector W ℓ) := ENNReal.ofReal (4*Real.exp (maxRingLogMassIncrement (pinnedVector i x)))*F x
  have hF : Measurable F := hf.comp (measurable_pi_apply i)
  have hH : Measurable H :=
    (ENNReal.measurable_ofReal.comp (((measurable_maxRingLogMassIncrement.comp
      (continuous_pinnedVector i).measurable).exp).const_mul _)).mul hF
  have hB := lintegral_matrixMarkedPinned_le_regression hW hℓ i
    (measurable_gammaAdjugateMark Adjacent) G
    (fun z ↦ (continuous_gammaAdjugateNumerator Adjacent).comp (continuous_id.sub continuous_const))
    (fun _ _ ↦ gammaAdjugateNumerator_nonneg _ _)
    (fun A x h ↦ ofReal_jacobianSq_mul_gammaAdjugateMark_le Adjacent A i x h) hF
  simp only [F,pinnedCoordinates_at_pin] at hB
  calc
    _ ≤ _ := hB
    _ ≤ ∫⁻ x in pinnedDomain i, rowActionDensity (pinnedVector i x) (x i • pinnedVector i x)*
      expectedPinnedSquaredJacobian i x*H x ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_pinnedDomain i)] with x hx
        let v := pinnedVector i x
        let d := rowActionDensity v (x i • v)
        let B := ENNReal.ofReal (4*Real.exp (maxRingLogMassIncrement v))
        by_cases hz : ‖x i‖≤1
        · have h := lintegral_gammaAdjugateNumerator_conditioned_le hW hℓ (x i) hz v hx
          rw [← expectedPinnedSquaredJacobian_eq_invariant i hx] at h
          change d*(∫⁻ y, ENNReal.ofReal (gammaAdjugateNumerator Adjacent
            (conditionedMatrix v (x i • v) y-x i • 1)) ∂rowsLaw W ℓ)*F x≤
            d*expectedPinnedSquaredJacobian i x*(B*F x)
          refine (mul_le_mul' (mul_le_mul' le_rfl h) le_rfl).trans_eq ?_
          change d*(B*expectedPinnedSquaredJacobian i x)*F x=_
          ac_rfl
        · have hx0 : F x=0 := hSupp _ (lt_of_not_ge hz)
          simp [F,hSupp _ (lt_of_not_ge hz),H,hx0]
    _ = _ := by
      rw [← lintegral_countingMeasure_pinnedCoordinates_kacRice hW hℓ i hH]
      simp only [H,F,pinnedCoordinates_at_pin]

end NHBandPoisson
