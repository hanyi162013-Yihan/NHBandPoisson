module

public import NHBandPoisson.CriticalRingWindowMaximumGaussianTail
public import NHBandPoisson.FiniteMeasureAllocationKernel

/-! The normalized expected mark distribution in a spectral window,
with both eigenline orientations available. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

def orientedRingEigenpairCountingMeasure (W L : ℕ) (left : Bool) :
    Measure (EigenpairMark W L) :=
  if left then leftEigenpairCountingMeasure W L else rightEigenpairCountingMeasure W L

instance (W L : ℕ) (left : Bool) : IsFiniteMeasure (orientedRingEigenpairCountingMeasure W L left) := by
  let : IsFiniteMeasure (rightEigenpairCountingMeasure W L) := ⟨by
    rw [rightEigenpairCountingMeasure_univ]
    exact ENNReal.natCast_lt_top _⟩
  cases left
  · exact ‹IsFiniteMeasure (rightEigenpairCountingMeasure W L)›
  · rw [orientedRingEigenpairCountingMeasure,ite_eq_left rfl,leftEigenpairCountingMeasure_eq_map]
    infer_instance

def ringWindowMarkIntensity {Y : Type*} [MeasurableSpace Y] {W L : ℕ}
    (left : Bool) (U : Set ℂ) (F : BandMatrix W L → Y) : Measure Y :=
  ((orientedRingEigenpairCountingMeasure W L left).restrict (U ×ˢ univ)).map (F ∘ Prod.snd)

theorem ringWindowMarkIntensity_apply {Y : Type*} [MeasurableSpace Y] {W L : ℕ}
    (left : Bool) {U : Set ℂ} {F : BandMatrix W L → Y} (hF : Measurable F)
    {S : Set Y} (hS : MeasurableSet S) :
    ringWindowMarkIntensity left U F S =
      orientedRingEigenpairCountingMeasure W L left (U ×ˢ (F ⁻¹' S)) := by
  rw [ringWindowMarkIntensity,Measure.map_apply (hF.comp measurable_snd) hS,
    Measure.restrict_apply ((hF.comp measurable_snd) hS)]
  congr 1
  ext p
  simp [Function.comp_def,and_comm]

theorem ringWindowMarkIntensity_univ {Y : Type*} [MeasurableSpace Y] {W L : ℕ}
    (left : Bool) {U : Set ℂ} (hU : MeasurableSet U) {F : BandMatrix W L → Y} (hF : Measurable F) :
    ringWindowMarkIntensity left U F univ = expectedSpectrum (matrixLaw W L) U := by
  rw [ringWindowMarkIntensity_apply left hF MeasurableSet.univ,preimage_univ]
  cases left
  · exact rightEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum hU
  · exact leftEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum hU

def ringWindowMarkProbability {Y : Type*} [MeasurableSpace Y] {W L : ℕ} (y₀ : Y)
    (left : Bool) (U : Set ℂ) (F : BandMatrix W L → Y) : ProbabilityMeasure Y :=
  let ρ := ringWindowMarkIntensity left U F
  let : IsFiniteMeasure ρ := by unfold ρ ringWindowMarkIntensity; infer_instance
  ⟨normalizeMeasureOr (Measure.dirac y₀) ρ,inferInstance⟩

theorem expectedSpectrum_smul_ringWindowMarkProbability
    {Y : Type*} [MeasurableSpace Y] {W L : ℕ} (y₀ : Y) (left : Bool)
    {U : Set ℂ} (hU : MeasurableSet U) {F : BandMatrix W L → Y} (hF : Measurable F) :
    expectedSpectrum (matrixLaw W L) U • (ringWindowMarkProbability y₀ left U F : Measure Y) =
      ringWindowMarkIntensity left U F := by
  rw [← ringWindowMarkIntensity_univ left hU hF]
  let ρ := ringWindowMarkIntensity left U F
  let : IsFiniteMeasure ρ := by unfold ρ ringWindowMarkIntensity; infer_instance
  exact smul_normalizeMeasureOr (Measure.dirac y₀) ρ

theorem integral_ringWindowMark_eq_mass_mul
    {Y : Type*} [MeasurableSpace Y] {W L : ℕ} (y₀ : Y) (left : Bool)
    {U : Set ℂ} (hU : MeasurableSet U) {F : BandMatrix W L → Y} (hF : Measurable F)
    {G : Y → ℝ} (hG : Measurable G) :
    (∫ p in U ×ˢ univ, G (F p.2) ∂orientedRingEigenpairCountingMeasure W L left) =
      (expectedSpectrum (matrixLaw W L)).real U *
        ∫ f, G f ∂(ringWindowMarkProbability y₀ left U F : Measure Y) := by
  have he := expectedSpectrum_smul_ringWindowMarkProbability y₀ left hU hF
  let μ := (orientedRingEigenpairCountingMeasure W L left).restrict (U ×ˢ univ)
  change (∫ p, G ((F ∘ Prod.snd) p) ∂μ) = _
  rw [← integral_map (hF.comp measurable_snd).aemeasurable hG.aestronglyMeasurable]
  change (∫ f, G f ∂ringWindowMarkIntensity left U F) = _
  rw [← he,integral_smul_measure,smul_eq_mul]
  rfl

theorem ringWindowMarkProbability_map {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {W L : ℕ} (y₀ : Y) (left : Bool) (U : Set ℂ)
    {F : BandMatrix W L → Y} {G : Y → Z} (hF : Measurable F) (hG : Measurable G) :
    (ringWindowMarkProbability y₀ left U F).map G =
      ringWindowMarkProbability (G y₀) left U (G ∘ F) := by
  let ρ := ringWindowMarkIntensity left U F
  have hMap : ρ.map G = ringWindowMarkIntensity left U (G ∘ F) :=
    Measure.map_map hG (hF.comp measurable_snd)
  have hMass : (ρ.map G) univ = ρ univ := by rw [Measure.map_apply hG MeasurableSet.univ,preimage_univ]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change (normalizeMeasureOr (Measure.dirac y₀) ρ).map G =
    normalizeMeasureOr (Measure.dirac (G y₀)) (ringWindowMarkIntensity left U (G ∘ F))
  rw [← hMap,normalizeMeasureOr,normalizeMeasureOr,hMass]
  by_cases hN : ρ univ = 0
  · rw [ite_eq_left hN,ite_eq_left hN,Measure.map_dirac' hG]
  · rw [ite_eq_right hN,ite_eq_right hN,ProbabilityTheory.cond,ProbabilityTheory.cond,
      Measure.restrict_univ,Measure.restrict_univ,Measure.map_smul _ hG.aemeasurable,hMass]

theorem real_ringWindowMarkProbability_le_of_rightKernel_le
    {Y : Type*} [MeasurableSpace Y] {m k : ℕ} (hk : 4 ≤ k+1) (y₀ : Y) (left : Bool)
    {U : Set ℂ} (hU : MeasurableSet U) {r : ℝ} (hSub : ∀ z ∈ U, ‖z‖ ≤ r)
    (hMass : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    {F : BandMatrix (m+2) (k+1) → Y} (hF : Measurable F) {S : Set Y} (hS : MeasurableSet S)
    {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ z : ℂ, ‖z‖ ≤ r →
      ((rightPointwiseEigenlineKernel (m+1) k z).map F).real S ≤ C) :
    (ringWindowMarkProbability y₀ left U F : Measure Y).real S ≤ C := by
  let ρ := ringWindowMarkIntensity left U F
  let A := F ⁻¹' S
  let : IsFiniteMeasure ρ := by unfold ρ ringWindowMarkIntensity; infer_instance
  let : IsMarkovKernel (rightPointwiseEigenlineKernel (m+1) k) :=
    isMarkovKernel_rightPointwiseEigenlineKernel _ _ hk
  have hA : MeasurableSet A := hF hS
  have hN : ρ univ ≠ 0 := by
    intro h
    have he := ringWindowMarkIntensity_univ left hU hF
    change ρ univ = _ at he
    rw [h] at he
    rw [measureReal_def,← he,ENNReal.toReal_zero] at hMass
    exact (lt_irrefl 0) hMass
  have hP' (z : ℂ) (hz : ‖z‖ ≤ r) :
      rightPointwiseEigenlineKernel (m+1) k z A ≤ ENNReal.ofReal C := by
    have h := hP z hz
    rw [map_measureReal_apply hF hS] at h
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ A)]
    exact ENNReal.ofReal_le_ofReal h
  have hPair := count_measure_prod_critical_maximum_gaussianTail hk hU hA.compl hSub (ε := C)
    (fun z hz ↦ by simpa only [compl_compl] using hP' z hz)
  have hρ : ρ S ≤ ENNReal.ofReal C*ρ univ := by
    unfold ρ
    rw [ringWindowMarkIntensity_apply left hF hS,
      ringWindowMarkIntensity_apply left hF MeasurableSet.univ,preimage_univ]
    cases left
    · simpa only [compl_compl,orientedRingEigenpairCountingMeasure,Bool.false_eq_true,ite_false] using hPair.1
    · simpa only [compl_compl,orientedRingEigenpairCountingMeasure,ite_true] using hPair.2
  change (normalizeMeasureOr (Measure.dirac y₀) ρ).real S ≤ C
  rw [normalizeMeasureOr,ite_eq_right hN,ProbabilityTheory.cond,Measure.restrict_univ,measureReal_def,
    Measure.smul_apply,smul_eq_mul]
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hC)
  calc
    _ ≤ (ρ univ)⁻¹*(ENNReal.ofReal C*ρ univ) := mul_le_mul_of_nonneg_left hρ zero_le
    _ = ENNReal.ofReal C := by rw [mul_left_comm,ENNReal.inv_mul_cancel hN (measure_ne_top _ _),mul_one]

end NHBandPoisson
