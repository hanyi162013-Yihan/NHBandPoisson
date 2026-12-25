module

public import NHBandPoisson.PoissonDirectionRingLine
public import NHBandPoisson.RingRadialDensityComparison
public import NHBandPoisson.GaussianPinnedBoxMeasure
public import NHBandPoisson.PinnedResolventKernel

/-! Bound the single row insertion by the total marked intensity before
integrating in the aligned pin chart. The test depends on the full line. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


variable {W : ℕ}

set_option maxHeartbeats 1000000 in
theorem gamma_test (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ)
    {F : BandVector W ℓ → ℝ≥0∞} (hF : Measurable F) (hSupp : ∀ x,1<‖x i‖ → F x=0) :
    (∫⁻ A, ∑ j : Fin (Fintype.card (Site W ℓ)),
      gammaAdjugateMark Adjacent A (orderedEigenvalues A j)*
        F (pinnedCoordinates i (indexedRightEigenpair j A)) ∂matrixLaw W ℓ)≤
    ∫⁻ p, ENNReal.ofReal (4*Real.exp (maxRingLogMassIncrement (pinnedVector i (pinnedCoordinates i p))))*
      F (pinnedCoordinates i p) ∂rightEigenpairCountingMeasure W ℓ := by
  let G (z : ℂ) (A : BandMatrix W ℓ) := gammaAdjugateNumerator Adjacent (A-z • 1)
  let H (x : BandVector W ℓ) := ENNReal.ofReal (4*Real.exp (maxRingLogMassIncrement (pinnedVector i x)))*F x
  have hH : Measurable H :=
    (ENNReal.measurable_ofReal.comp (((measurable_maxRingLogMassIncrement.comp
      (continuous_pinnedVector i).measurable).exp).const_mul _)).mul hF
  have hB := lintegral_matrixMarkedPinned_le_regression hW hℓ i
    (measurable_gammaAdjugateMark Adjacent) G
    (fun z ↦ (continuous_gammaAdjugateNumerator Adjacent).comp (continuous_id.sub continuous_const))
    (fun _ _ ↦ gammaAdjugateNumerator_nonneg _ _)
    (fun A x h ↦ ofReal_jacobianSq_mul_gammaAdjugateMark_le Adjacent A i x h) hF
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
          simp [H,hx0]
    _ = _ := by
      rw [← lintegral_countingMeasure_pinnedCoordinates_kacRice hW hℓ i hH]

abbrev support (W ℓ : ℕ) : BoxEntrySupport W ℓ := fun p ↦ Adjacent p.1.1 p.2.1

def observation (i : Site W ℓ) (p : ℂ × BandMatrix W ℓ) : ℂ × BandVector W ℓ :=
  (p.1, pinnedRowCandidate p.2 p.1 i)

theorem measurable_observation (i : Site W ℓ) : Measurable (observation i) := by
  have h := (measurable_pinnedRowCandidate_joint i).comp
    (show Measurable (Prod.swap : ℂ × BandMatrix W ℓ → BandMatrix W ℓ × ℂ) from measurable_swap)
  exact (measurable_fst : Measurable (Prod.fst : ℂ × BandMatrix W ℓ → ℂ)).prodMk h

def matrixTest (i : Site W ℓ) (c : ℝ) (f : ℂ → ℝ≥0∞) :=
  rowTest i c f ∘ observation i

theorem measurable_matrixTest (i : Site W ℓ) (c : ℝ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (matrixTest i c f) :=
  (measurable_rowTest i c hf).comp (measurable_observation i)

theorem candidate_eigen (A : BandMatrix W ℓ) (hS : A.charpoly.Separable)
    (hC : ∀ i,IsCoprime A.charpoly (principalMinor A i).charpoly)
    (i : Site W ℓ) (j : Fin (Fintype.card (Site W ℓ))) :
    pinnedRowCandidate A (orderedEigenvalues A j) i =
      pinnedVector i (pinnedCoordinates i (indexedRightEigenpair j A)) := by
  let z := orderedEigenvalues A j
  have h := mem_boxSpectralRegularSet_orderedEigenvalues A hS hC j
  have hb := (eval_principalMinor_charpoly_ne_zero_iff A i z).mp (h.2.2 i)
  obtain ⟨v,hv,he,hP⟩ := orderedRightLine_spec hS j
  have hz : shiftedBandMatrix A z *ᵥ v=0 := by
    rw [shiftedBandMatrix,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,he,sub_self]
  have hc := eq_smul_pinnedRowCandidate_of_retainedEquations A z i hb v
    (fun j _ ↦ by rw [hz]; rfl)
  have hi : v i ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at hc
    simp [hc,totalMass,blockMass] at hv
  change pinnedRowCandidate A z i = pinnedVector i (pinnedCoordinates i (z,orderedRightLine A j))
  rw [hP,pinnedVector_of_coordinates i z hi,show (v i)⁻¹ • v =
    (v i)⁻¹ • (v i • pinnedRowCandidate A z i) from congrArg ((v i)⁻¹ • ·) hc,inv_smul_smul₀ hi]

theorem single_le (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    gaussianRowSpectralMark W A z i (Function.Embedding.subtype
      (fun b : Site W ℓ ↦ Adjacent i.1 b.1)) ≤ boxTotalSpectralMark Adjacent A z := by
  unfold boxTotalSpectralMark
  apply Finset.single_le_sum (a := i) _ (Finset.mem_univ i)
  exact fun _ _ ↦ zero_le

theorem row_gamma (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (c : ℝ) {f : ℂ → ℝ≥0∞}
    (hf : Measurable f) (hSupp : ∀ z,1<‖z‖ → f z=0) :
    (∫⁻ z,boxRowMarkedDensity (support W ℓ) i (matrixTest i c f) z) ≤
      ENNReal.ofReal 4 * ∫⁻ p,markedLineTest i c f p ∂rightEigenpairCountingMeasure W ℓ := by
  have h0 (x : BandVector W ℓ) (hx : 1<‖x i‖) : lineTest i c f x = 0 := by
    simp [lineTest,rowTest,hSupp _ hx]
  rw [← lintegral_ringRowMarkedSpectralSum hW i (measurable_matrixTest i c hf)]
  refine le_trans ?_ ((gamma_test hW hℓ i (measurable_lineTest i c hf) h0).trans_eq ?_)
  · apply lintegral_mono_ae
    filter_upwards [ae_charpoly_separable (ℓ:=ℓ) hW,ae_charpoly_coprime_principalMinors hW hℓ]
      with A hS hC
    apply Finset.sum_le_sum
    intro j _
    let z := orderedEigenvalues A j
    have h := mem_boxSpectralRegularSet_orderedEigenvalues A hS hC j
    have he : matrixTest i c f (z,A) = lineTest i c f (pinnedCoordinates i (indexedRightEigenpair j A)) := by
      simp only [matrixTest,Function.comp_apply,observation,lineTest]
      rw [pinnedCoordinates_at_pin]
      rw [show pinnedRowCandidate A z i = _ from candidate_eigen A hS hC i j]
      rfl
    dsimp only
    rw [he]
    apply mul_le_mul' _ le_rfl
    rw [← boxTotalSpectralMark_eq_gammaAdjugateMark Adjacent hW A z h.2.1
      (fun b ↦ (eval_principalMinor_charpoly_ne_zero_iff A b z).mp (h.2.2 b))]
    exact single_le A z i
  · rw [← lintegral_const_mul _ (measurable_markedLineTest i c hf)]
    exact lintegral_congr fun p ↦ by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),mul_assoc]; rfl

end NHBandPoisson.DirectionRing

