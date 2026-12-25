module

public import NHBandPoisson.RealThresholdDisagreement
public import Mathlib.Probability.CDF

/-! Any coupling must pay at least the integrated tail difference.
At a fixed threshold, the bound is an equality when the two indicators
are ordered almost surely. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem integrable_and_integral_threshold_sub_of_marginals
    {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    (h₁ : π.map Prod.fst = μ) (h₂ : π.map Prod.snd = ν) (t : ℝ) :
    let F (p : ℝ × ℝ) := realThresholdIndicator t p.1-realThresholdIndicator t p.2
    Integrable F π ∧ (∫ p, F p ∂π) = μ.real (Ioi t)-ν.real (Ioi t) := by
  intro F
  let f := realThresholdIndicator t
  have hf : Measurable f := measurable_realThresholdIndicator t
  have hf₁ : Integrable (fun p : ℝ × ℝ ↦ f p.1) π :=
    ((integrable_realThresholdIndicator (π.map Prod.fst) t).comp_aemeasurable
      measurable_fst.aemeasurable)
  have hf₂ : Integrable (fun p : ℝ × ℝ ↦ f p.2) π :=
    ((integrable_realThresholdIndicator (π.map Prod.snd) t).comp_aemeasurable
      measurable_snd.aemeasurable)
  refine ⟨hf₁.sub hf₂,?_⟩
  change (∫ p, f p.1-f p.2 ∂π) = μ.real (Ioi t)-ν.real (Ioi t)
  rw [integral_sub hf₁ hf₂,← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    ← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,h₁,h₂]
  simp only [f,integral_realThresholdIndicator]

theorem ofReal_abs_tail_sub_le_lintegral_realThresholdDisagreement
    {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    (h₁ : π.map Prod.fst = μ) (h₂ : π.map Prod.snd = ν) (t : ℝ) :
    ENNReal.ofReal |μ.real (Ioi t)-ν.real (Ioi t)| ≤
      ∫⁻ p, realThresholdDisagreement t p ∂π := by
  obtain ⟨hI,hEq⟩ := integrable_and_integral_threshold_sub_of_marginals h₁ h₂ t
  rw [← hEq]
  refine (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans_eq ?_
  exact ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun _ ↦ abs_nonneg _)

theorem ofReal_abs_tail_sub_eq_lintegral_realThresholdDisagreement_of_ae_order
    {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    (h₁ : π.map Prod.fst = μ) (h₂ : π.map Prod.snd = ν) (t : ℝ)
    (h : (∀ᵐ p ∂π, realThresholdIndicator t p.1 ≤ realThresholdIndicator t p.2) ∨
      (∀ᵐ p ∂π, realThresholdIndicator t p.2 ≤ realThresholdIndicator t p.1)) :
    ENNReal.ofReal |μ.real (Ioi t)-ν.real (Ioi t)| =
      ∫⁻ p, realThresholdDisagreement t p ∂π := by
  obtain ⟨hI,hEq⟩ := integrable_and_integral_threshold_sub_of_marginals h₁ h₂ t
  let F (p : ℝ × ℝ) := realThresholdIndicator t p.1-realThresholdIndicator t p.2
  have hI' : Integrable F π := hI
  rw [← hEq]
  change ENNReal.ofReal |∫ p, F p ∂π| = ∫⁻ p, ENNReal.ofReal |F p| ∂π
  rw [← ofReal_integral_eq_lintegral_ofReal hI'.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
  congr 1
  rcases h with hle | hge
  · have hn : ∀ᵐ p ∂π, F p ≤ 0 := hle.mono fun _ hp ↦ sub_nonpos.mpr hp
    have hA : (fun p ↦ |F p|) =ᵐ[π] fun p ↦ -F p :=
      hn.mono (fun _ hp ↦ abs_of_nonpos hp)
    rw [abs_of_nonpos (integral_nonpos_of_ae hn),integral_congr_ae hA,integral_neg]
  · have hn : ∀ᵐ p ∂π, 0 ≤ F p := hge.mono fun _ hp ↦ sub_nonneg.mpr hp
    rw [abs_of_nonneg (integral_nonneg_of_ae hn),integral_congr_ae (hn.mono fun _ hp ↦ abs_of_nonneg hp)]

theorem lintegral_abs_tail_sub_le_coupling_cost
    {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    (h₁ : π.map Prod.fst = μ) (h₂ : π.map Prod.snd = ν) :
    (∫⁻ t, ENNReal.ofReal |μ.real (Ioi t)-ν.real (Ioi t)|) ≤
      ∫⁻ p, ENNReal.ofReal |p.1-p.2| ∂π := by
  rw [lintegral_abs_sub_eq_lintegral_realThresholdDisagreement]
  exact lintegral_mono (ofReal_abs_tail_sub_le_lintegral_realThresholdDisagreement h₁ h₂)

end NHBandPoisson
