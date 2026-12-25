module

public import NHBandPoisson.BandPairSpectralBranch
public import NHBandPoisson.BandPairChartJacobian

/-! Change variables from the independent Gaussian entries to a pair
of labelled eigenvalues, their pinned lines, and the free entries. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

set_option maxHeartbeats 1800000 in
theorem setLIntegral_bandPairLabeledGaussianChart (hW : 0<W) (q : BandPairPivots G W)
    (hq : ∀ r, q r≠bandPairDiagonalLabel G r) (i : Site W ℓ) (j k : PairEigenLabel W ℓ)
    {F : BandMatrix W ℓ × (BandVector W ℓ × BandVector W ℓ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A in bandPairMatrixGoodSet q i j k, F (A,pinnedIndexedPair i j k A) ∂bandPairMatrixLaw G W) =
    ∫⁻ x in bandPairSpectralBranch q i j k,
      ENNReal.ofReal |(fderiv ℝ (bandPinnedPairChart q i) x).det| *
      (bandPairActiveGaussianDensity G (bandPinnedPairMatrix q i x)*F (bandPinnedPairMatrix q i x,x.1)) := by
  let B := bandPairSpectralBranch q i j k
  let S := bandPairMatrixGoodSet q i j k
  let T := bandPairOutputMatrix q
  let φ := bandPinnedPairChart q i
  let H (A : BandMatrix W ℓ) := F (A,pinnedIndexedPair i j k A)
  let I (x : BandPairChartCoordinates q) := bandPairActiveGaussianDensity G (T x)*H (T x)
  have hS : MeasurableSet S := measurableSet_bandPairMatrixGoodSet q i j k
  have hT : Measurable T := measurable_bandPairOutputMatrix q hq
  have hH : Measurable H := hF.comp (measurable_id.prodMk (measurable_pinnedIndexedPair i j k))
  have hIH : Measurable ((S.indicator H) ∘ T) := (hH.indicator hS).comp hT
  have hLaw : bandPairMatrixLaw G W=(bandPairSplitCoordinatesLaw q (entryLaw W)).map T :=
    bandPairMatrixLaw_eq_map_joinPairRows q hq
  have hSplit : (∫⁻ A in S, H A ∂bandPairMatrixLaw G W)=∫⁻ y in T ⁻¹' S, I y := by
    rw [← lintegral_indicator hS,hLaw,lintegral_map (hH.indicator hS) hT]
    change (∫⁻ y, ((S.indicator H) ∘ T) y ∂bandPairSplitCoordinatesLaw q (entryLaw W))=_
    rw [lintegral_bandPairSplitCoordinatesLaw hW q hq hIH,← lintegral_indicator (hS.preimage hT)]
    apply lintegral_congr
    intro y
    change bandPairActiveGaussianDensity G (T y)*S.indicator H (T y)=(T ⁻¹' S).indicator I y
    by_cases hy : T y∈S
    · rw [indicator_of_mem hy,indicator_of_mem (show y∈T ⁻¹' S from hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (show y∉T ⁻¹' S from hy),mul_zero]
  change (∫⁻ A in S, H A ∂bandPairMatrixLaw G W)=_
  rw [hSplit,← image_bandPairSpectralBranch q hq i j k]
  let E := BandVector W ℓ × BandVector W ℓ
  let J := BandPairFreeRows q
  letI : IsAddHaarMeasure (volume : Measure E) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (BandVector W ℓ)) volume
  letI : IsAddHaarMeasure (volume : Measure (BandPairChartCoordinates q)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure E) (volume : Measure J)
  have hJac : (∫⁻ y in φ '' B, I y) =
      ∫⁻ x in B, ENNReal.ofReal |(fderiv ℝ φ x).det| *I (φ x) :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (BandPairChartCoordinates q))
      (measurableSet_bandPairSpectralBranch q i j k)
      (fun x hx ↦ by
        have h := (differentiableAt_bandPinnedPairChart q i x hx.1.1).restrictScalars ℝ
        exact h.hasFDerivAt.hasFDerivWithinAt)
      (bandPinnedPairChart_injOn_spectralBranch q i j k) I
  rw [hJac]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_bandPairSpectralBranch q i j k)] with x hx
  have hA : T (φ x)=bandPinnedPairMatrix q i x := bandPairOutputMatrix_chart q i x
  unfold I H
  rw [hA,pinnedIndexedPair_bandPinnedPairMatrix_eq q i hx]

end NHBandPoisson
