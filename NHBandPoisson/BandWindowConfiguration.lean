module

public import NHBandPoisson.WindowConfigurationQuantizedObservables
public import NHBandPoisson.PoissonUnfoldedOpenWindowMean

/-! Restricting an unfolded matrix spectrum to a Borel observation
window, with an exact almost-sure comparison across area-null sets. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

noncomputable def scaledBandWindowConfiguration {W L : ℕ}
    (s : ℝ) (z : ℂ) (B : Set ℂ) (A : BandMatrix W L) : PlanarVagueMeasure :=
  configuration (windowState B (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)))

theorem measurable_scaledBandWindowConfiguration {W L : ℕ} (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (scaledBandWindowConfiguration (W:=W) (L:=L) s z B) :=
  continuous_configuration.measurable.comp
    ((measurable_windowState hB).comp (measurable_unfoldedRingEigenvalues s z))

theorem scaledBandWindowConfiguration_eq_of_diffCount_zero {W L : ℕ} (s : ℝ) (z : ℂ)
    {U Q : Set ℂ} (hU : MeasurableSet U) (hQ : MeasurableSet Q) (hSub : U⊆Q)
    (A : BandMatrix W L) (hZero : scaledBandWindowCount s z (Q\U) A=0) :
    scaledBandWindowConfiguration s z U A=scaledBandWindowConfiguration s z Q A := by
  let x := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  have hMass : (ofFinite x).measure (Q\U)=0 := by
    rw [measure_ofFinite_eq_windowCount x (hQ.diff hU)]
    change ((scaledBandWindowCount s z (Q\U) A:ℕ):ℝ≥0∞)=0
    rw [hZero,Nat.cast_zero]
  have hEq : U=ᵐ[(ofFinite x).measure] Q := ae_eq_set.mpr
    ⟨by rw [sdiff_eq_empty.mpr hSub,measure_empty],hMass⟩
  apply ext_measure
  change (configuration (windowState U x)).measure=(configuration (windowState Q x)).measure
  rw [measure_configuration_windowState_eq_restrict U hU,measure_configuration_windowState_eq_restrict Q hQ,
    Measure.restrict_congr_set hEq]

theorem windowLaw_eq_of_ae_eq {U Q : Set ℂ} (hUb : Bornology.IsBounded U) (hQb : Bornology.IsBounded Q)
    (h : U=ᵐ[(volume:Measure ℂ)] Q) : windowLaw U hUb=windowLaw Q hQb := by
  apply ProbabilityMeasure.toMeasure_injective
  change (stateLaw ((volume:Measure ℂ).restrict U)).map configuration=
    (stateLaw ((volume:Measure ℂ).restrict Q)).map configuration
  rw [Measure.restrict_congr_set h]

private theorem ae_scaledBandWindowCount_eq_zero_of_integral_zero {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B)
    (h : (∫ A,(scaledBandWindowCount s z B A:ℝ) ∂μ)=0) :
    ∀ᵐ A ∂μ,scaledBandWindowCount s z B A=0 := by
  have he := (integral_eq_zero_iff_of_nonneg (fun A ↦ Nat.cast_nonneg (scaledBandWindowCount s z B A))
    (integrable_scaledBandWindowCount_real μ s z hB)).mp h
  filter_upwards [he] with A hA
  change (scaledBandWindowCount s z B A:ℝ)=0 at hA
  exact_mod_cast hA

theorem ae_scaledRingWindowCount_eq_zero_of_null {W L : ℕ} (hW : 0<W) (hL : 0<L)
    {s : ℝ} (hs : 0<s) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) (hNull : volume B=0) :
    ∀ᵐ A ∂matrixLaw W L,scaledBandWindowCount s z B A=0 := by
  apply ae_scaledBandWindowCount_eq_zero_of_integral_zero _ _ _ hB
  rw [integral_scaledRingWindowCount_eq_density hW hL hs z hB,
    Measure.restrict_eq_zero.mpr hNull,integral_zero_measure,mul_zero]

theorem ae_scaledOpenWindowCount_eq_zero_of_null {W L : ℕ} (hW : 0<W) (hL : 0<L)
    {s : ℝ} (hs : 0<s) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) (hNull : volume B=0) :
    ∀ᵐ A ∂openMatrixLaw W L,scaledBandWindowCount s z B A=0 := by
  apply ae_scaledBandWindowCount_eq_zero_of_integral_zero _ _ _ hB
  rw [integral_scaledOpenWindowCount_eq_density hW hL hs z hB,
    Measure.restrict_eq_zero.mpr hNull,integral_zero_measure,mul_zero]

end NHBandPoisson
