module

public import NHBandPoisson.LocalizationCounts
public import NHBandPoisson.OpenLineLocalization

/-! The expected localization failure count is bounded by the same
fraction of the expected spectral count for ordinary open paths. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem openRightCountingMeasure_localizationFailure_le (m n : ℕ)
    {s : Set ℂ} (hs : MeasurableSet s) (hs₁ : ∀ z∈s,‖z‖≤1)
    {ε : ℝ} (hε : 0<ε) (hε' : ε<1/2) :
    openRightEigenpairCountingMeasure (m+1) (n+1)
      (s ×ˢ (openLocalizedLineMarks (m+1) (n+1) 800000009 ε)ᶜ) ≤
    ENNReal.ofReal ε * openRightEigenpairCountingMeasure (m+1) (n+1) (s ×ˢ univ) := by
  let : IsMarkovKernel (openRightPointwiseEigenlineKernel m n) :=
    isMarkovKernel_openRightPointwiseEigenlineKernel m n
  have hD : Measurable (finiteOpenDensity (m+1) (n+1)) :=
    (measurable_gaussianSpectrumDensity _ _).const_mul _
  exact count_measure_prod_le_of_pointwise (g:=id) measurable_id (hD.const_mul _)
    (lintegral_openCountingMeasure_rightPointwiseEigenlineKernel m n) hs
    (measurableSet_openLocalizedLineMarks _ _ _ _) (by linarith)
    (fun z hz ↦ openRightPointwiseEigenlineKernel_localized m n z (hs₁ z hz) hε hε')

theorem openLeftCountingMeasure_localizationFailure_le (m n : ℕ)
    {s : Set ℂ} (hs : MeasurableSet s) (hs₁ : ∀ z∈s,‖z‖≤1)
    {ε : ℝ} (hε : 0<ε) (hε' : ε<1/2) :
    openLeftEigenpairCountingMeasure (m+1) (n+1)
      (s ×ˢ (openLocalizedLineMarks (m+1) (n+1) 800000009 ε)ᶜ) ≤
    ENNReal.ofReal ε * openLeftEigenpairCountingMeasure (m+1) (n+1) (s ×ˢ univ) := by
  let : IsMarkovKernel (openLeftPointwiseEigenlineKernel m n) :=
    isMarkovKernel_openLeftPointwiseEigenlineKernel m n
  have hD : Measurable (finiteOpenDensity (m+1) (n+1)) :=
    (measurable_gaussianSpectrumDensity _ _).const_mul _
  exact count_measure_prod_le_of_pointwise (g:=Complex.conjCLE) Complex.conjCLE.continuous.measurable
    (hD.const_mul _) (lintegral_openCountingMeasure_leftPointwiseEigenlineKernel m n) hs
    (measurableSet_openLocalizedLineMarks _ _ _ _) (by linarith)
    (fun z hz ↦ openLeftPointwiseEigenlineKernel_localized m n z (hs₁ z hz) hε hε')

end NHBandPoisson
