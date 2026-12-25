module

public import NHBandPoisson.GammaMarkedRegression

/-! Integrate the fixed right-line factor-four bound against the full
periodic eigenpair intensity. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def inverseOverlapMark (p : ℂ × BandMatrix W ℓ) : ℝ≥0∞ :=
  ENNReal.ofReal (inverseOverlapByAdjugate (p.2-p.1 • 1))

theorem measurable_inverseOverlapMark : Measurable (inverseOverlapMark (W := W) (ℓ := ℓ)) :=
  ENNReal.measurable_ofReal.comp (measurable_inverseOverlapByAdjugate.comp
    ((continuous_snd.sub (continuous_fst.smul continuous_const)) :
      Continuous (fun p : ℂ × BandMatrix W ℓ ↦ p.2-p.1 • (1 : BandMatrix W ℓ))).measurable)

theorem lintegral_inverseOverlapAdjugateNumerator_conditioned (z : ℂ) (v : BandVector W ℓ) :
    (∫⁻ y, ENNReal.ofReal (inverseOverlapAdjugateNumerator (conditionedMatrix v (z • v) y-z • 1))
      ∂rowsLaw W ℓ)=expectedInverseOverlapAdjugateNumerator z v := by
  unfold expectedInverseOverlapAdjugateNumerator
  rw [← rowsLaw_map_matrixFromRows,lintegral_map (measurable_inverseOverlapAdjugateNumerator_regression _ _)
    (measurable_matrixFromRows W ℓ)]
  apply lintegral_congr
  intro y
  rw [matrixRegression_matrixFromRows]

set_option maxHeartbeats 1000000 in
theorem lintegral_inverseOverlapMark_le (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) (hSupp : ∀ z, 1<‖z‖ → f z=0) :
    (∫⁻ A, ∑ j : Fin (Fintype.card (Site W ℓ)),
      inverseOverlapMark (orderedEigenvalues A j,A)*f (orderedEigenvalues A j) ∂matrixLaw W ℓ)≤
    4*∫⁻ p : EigenpairMark W ℓ, f p.1 ∂rightEigenpairCountingMeasure W ℓ := by
  let G (z : ℂ) (A : BandMatrix W ℓ) := inverseOverlapAdjugateNumerator (A-z • 1)
  let F (x : BandVector W ℓ) := f (x i)
  let H (x : BandVector W ℓ) := 4*F x
  have hF : Measurable F := hf.comp (measurable_pi_apply i)
  have hH : Measurable H := hF.const_mul _
  have hU (A : BandMatrix W ℓ) (x : BandVector W ℓ)
      (h : A *ᵥ pinnedVector i x=x i • pinnedVector i x) :
      ENNReal.ofReal (‖(pinnedResidualJacobianMatrix A i x).det‖^2)*inverseOverlapMark (x i,A)≤
        ENNReal.ofReal (G (x i) A) := by
    rw [norm_det_pinnedResidualJacobian_eq_charpoly_coeff _ _ _ h]
    unfold inverseOverlapMark G
    dsimp only
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (charpolyCoeff_mul_inverseOverlapByAdjugate_le _)
  have hB := lintegral_matrixMarkedPinned_le_regression hW hℓ i measurable_inverseOverlapMark G
    (fun z ↦ continuous_inverseOverlapAdjugateNumerator.comp (continuous_id.sub continuous_const))
    (fun _ _ ↦ inverseOverlapAdjugateNumerator_nonneg _) hU hF
  simp only [F,pinnedCoordinates_at_pin] at hB
  calc
    _ ≤ _ := hB
    _ ≤ ∫⁻ x in pinnedDomain i, rowActionDensity (pinnedVector i x) (x i • pinnedVector i x)*
      expectedPinnedSquaredJacobian i x*H x ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_pinnedDomain i)] with x hx
        let v := pinnedVector i x
        let d := rowActionDensity v (x i • v)
        have hG : (∫⁻ y, ENNReal.ofReal (G (x i) (conditionedMatrix v (x i • v) y)) ∂rowsLaw W ℓ)=
            expectedInverseOverlapAdjugateNumerator (x i) v :=
          lintegral_inverseOverlapAdjugateNumerator_conditioned _ _
        rw [hG]
        by_cases hz : ‖x i‖≤1
        · have h := expectedInverseOverlapAdjugateNumerator_le hW (by omega) (x i) hz v
            (blockMass_pos_of_coords_ne_zero hW v hx)
          rw [← expectedPinnedSquaredJacobian_eq_invariant i hx] at h
          change d*expectedInverseOverlapAdjugateNumerator (x i) v*F x≤d*expectedPinnedSquaredJacobian i x*(4*F x)
          exact (mul_le_mul' (mul_le_mul' le_rfl h) le_rfl).trans_eq (by ac_rfl)
        · have hx0 : F x=0 := hSupp _ (lt_of_not_ge hz)
          simp [F,hSupp _ (lt_of_not_ge hz),H,hx0]
    _ = _ := by
      rw [← lintegral_countingMeasure_pinnedCoordinates_kacRice hW hℓ i hH]
      simp only [H,F,pinnedCoordinates_at_pin]
      exact lintegral_const_mul _ (hf.comp measurable_fst)

end NHBandPoisson
