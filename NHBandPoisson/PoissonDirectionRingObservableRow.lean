module

public import NHBandPoisson.PoissonDirectionRingObservableLine

/-! The marked row calculation for an arbitrary open event.
Cancellation is pointwise in the spectral parameter. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix NNReal

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}

namespace OpenProfileEvent

variable {W : ℕ}

def matrixTest (i : Site W ℓ) (E : OpenProfileEvent W ℓ) (f : ℂ → ℝ≥0∞) :=
  rowTest i E f ∘ observation i

theorem measurable_matrixTest (i : Site W ℓ) (E : OpenProfileEvent W ℓ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (matrixTest i E f) :=
  (measurable_rowTest i E hf).comp (measurable_observation i)

theorem row_gamma (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (E : OpenProfileEvent W ℓ) {f : ℂ → ℝ≥0∞}
    (hf : Measurable f) (hSupp : ∀ z,1<‖z‖ → f z=0) :
    (∫⁻ z,boxRowMarkedDensity (support W ℓ) i (matrixTest i E f) z) ≤
      ENNReal.ofReal 4 * ∫⁻ p,markedLineTest i E f p ∂rightEigenpairCountingMeasure W ℓ := by
  have h0 (x : BandVector W ℓ) (hx : 1<‖x i‖) : lineTest i E f x = 0 := by
    simp [lineTest,rowTest,hSupp _ hx]
  rw [← lintegral_ringRowMarkedSpectralSum hW i (measurable_matrixTest i E hf)]
  refine le_trans ?_ ((gamma_test hW hℓ i (measurable_lineTest i E hf) h0).trans_eq ?_)
  · apply lintegral_mono_ae
    filter_upwards [ae_charpoly_separable (ℓ:=ℓ) hW,ae_charpoly_coprime_principalMinors hW hℓ]
      with A hS hC
    apply Finset.sum_le_sum
    intro j _
    let z := orderedEigenvalues A j
    have h := mem_boxSpectralRegularSet_orderedEigenvalues A hS hC j
    have he : matrixTest i E f (z,A) = lineTest i E f (pinnedCoordinates i (indexedRightEigenpair j A)) := by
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
  · rw [← lintegral_const_mul _ (measurable_markedLineTest i E hf)]
    exact lintegral_congr fun p ↦ by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),mul_assoc]; rfl

def event (i : Site W ℓ) (E : OpenProfileEvent W ℓ) (z : ℂ) : Set (BandMatrix W ℓ) :=
  {A | (z,pinnedRowCandidate A z i) ∈ E.vector}

theorem measurableSet_event (i : Site W ℓ) (E : OpenProfileEvent W ℓ) (z : ℂ) : MeasurableSet (event i E z) := by
  have h : Measurable (fun A : BandMatrix W ℓ ↦ (z,A)) := measurable_const.prodMk measurable_id
  exact ((measurable_observation i).comp h) (E.open_vector).measurableSet

def risk (i : Site W ℓ) (E : OpenProfileEvent W ℓ) (z : ℂ) := matrixLaw W ℓ (event i E z)

theorem measurable_risk (i : Site W ℓ) (E : OpenProfileEvent W ℓ) : Measurable (risk i E) := by
  let T : Set (ℂ × BandMatrix W ℓ) := {p | (p.1,pinnedRowCandidate p.2 p.1 i) ∈ E.vector}
  have hT : MeasurableSet T := measurable_observation i (E.open_vector).measurableSet
  let G : ℂ × BandMatrix W ℓ → ℝ≥0∞ := T.indicator (fun _ ↦ 1)
  have hG : Measurable G := measurable_const.indicator hT
  have he : risk i E = fun z ↦ ∫⁻ A,G (z,A) ∂matrixLaw W ℓ := by
    funext z
    exact (lintegral_indicator_one (measurableSet_event i E z)).symm
  rw [he]
  exact hG.lintegral_prod_right'

private theorem cancel_scalar (t : ℝ) (a : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (-t)/Real.pi)*(ENNReal.ofReal (Real.exp t)*a) =
      ENNReal.ofReal Real.pi⁻¹ * a := by
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  have he : (Real.exp (-t)/Real.pi)*Real.exp t = Real.pi⁻¹ := by
    rw [div_mul_eq_mul_div,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_div]
  rw [he]

set_option maxHeartbeats 800000 in
theorem cancel_point (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (E : OpenProfileEvent W ℓ) (z : ℂ)
    (f : ℂ → ℝ≥0∞) (A : BandMatrix W ℓ) (ξ : BoxRowColumns (support W ℓ) i → ℂ) :
    boxPinnedMarkedIntegrand (support W ℓ) i z (matrixTest i E f) A ξ =
      (event i E z).indicator (fun _ ↦ ENNReal.ofReal Real.pi⁻¹ * f z) A := by
  let e := Function.Embedding.subtype (fun j ↦ support W ℓ (i,j))
  let v := pinnedRowCandidate A z i
  have hv : gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z i e =
      neighborhoodMass v i.1 / (3*(W:ℝ)) := by
    rw [gaussianRowSpectralVariance_eq_rowNorm_sq hW,gaussianRowNorm_sq]
    exact congrArg (· / (3*(W:ℝ))) (rowSupportMass_eq_neighborhoodMass hW (by omega) i v)
  change ENNReal.ofReal (Real.exp (-‖z‖^2 /
    gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z i e) / Real.pi) *
      rowTest i E f (z,pinnedRowCandidate (gaussianPinnedBoxMatrix (support W ℓ) A z i ξ) z i) = _
  rw [pinnedRowCandidate_gaussianPinnedBoxMatrix,hv,neg_div]
  unfold rowTest
  by_cases h : A ∈ event i E z
  · rw [indicator_of_mem h]
    change (z,pinnedRowCandidate A z i) ∈ E.vector at h
    rw [indicator_of_mem h]
    exact cancel_scalar (correction i z v) (f z)
  · rw [indicator_of_notMem h]
    change (z,pinnedRowCandidate A z i) ∉ E.vector at h
    rw [indicator_of_notMem h,mul_zero]

set_option maxHeartbeats 800000 in
theorem cancel_row (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (E : OpenProfileEvent W ℓ) (z : ℂ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    boxRowMarkedDensity (support W ℓ) i (matrixTest i E f) z =
      ENNReal.ofReal Real.pi⁻¹ * (risk i E z * f z) := by
  let P := support W ℓ
  let μ := matrixLaw W ℓ
  let ν := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
  let G (p : BandMatrix W ℓ × (BoxRowColumns P i → ℂ)) :=
    boxPinnedMarkedIntegrand P i z (matrixTest i E f) p.1 p.2
  have hG : Measurable G := measurable_boxPinnedMarkedIntegrand P i z (measurable_matrixTest i E hf)
  refine (boxRowMarkedDensity_eq_lintegral_pinnedBox P i z μ
    (matrixLaw_eq_map_splitBoxRow W ℓ i) (measurable_matrixTest i E hf)).trans ?_
  change (∫⁻ p,G p ∂μ.prod ν) = _
  rw [lintegral_prod _ hG.aemeasurable]
  have h (A) : (∫⁻ ξ,G (A,ξ) ∂ν) =
      (event i E z).indicator (fun _ ↦ ENNReal.ofReal Real.pi⁻¹ * f z) A := by
    refine (lintegral_congr fun ξ ↦ cancel_point hW hℓ i E z f A ξ).trans ?_
    rw [lintegral_const,measure_univ,mul_one]
  simp_rw [h]
  rw [lintegral_indicator (measurableSet_event i E z),setLIntegral_const]
  change ENNReal.ofReal Real.pi⁻¹ * f z * risk i E z = _
  ac_rfl


end OpenProfileEvent


end NHBandPoisson.DirectionRing

