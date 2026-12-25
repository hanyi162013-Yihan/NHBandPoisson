module

public import PeriodicBands.ExcessNoiseEnergy
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # A uniform vanishing original-noise energy cutoff with only second moments

For at most w² independently sampled original labels and weights squared at
most B, the probability that their averaged energy exceeds B+2 is at most
B²/w + B times a vanishing finite-family excess budget. This is a sufficient
replacement for the tail modulus in (C.18)--(C.19).
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem bounded_energy_bad_probability {ι : Type*} [Fintype ι]
    (laws : ι → RealEntryLaw) {w : ℕ} (hw : 0 < w) (hCard : Fintype.card ι ≤ w ^ 2)
    (θ : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i, θ i ^ 2 ≤ B) :
    (Measure.pi (fun i => (laws i).law)).real {x | B + 1 < boundedEnergyAverage w θ x} ≤ B ^ 2 / w := by
  let μ := Measure.pi (fun i => (laws i).law)
  let X := boundedEnergyAverage w θ
  have hMean : (∫ x, X x ∂μ) ≤ B := original_bounded_energy_expectation laws hw hCard θ hB hθ
  have hCheb := meas_ge_le_variance_div_sq (original_bounded_energy_memLp laws w θ) (show (0 : ℝ) < 1 by norm_num)
  simp only [one_pow, div_one] at hCheb
  have hChebReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCheb
  rw [ENNReal.toReal_ofReal (variance_nonneg _ _)] at hChebReal
  have hSub : {x | B + 1 < X x} ⊆ {x | (1 : ℝ) ≤ |X x - ∫ y, X y ∂μ|} := by
    intro x hx
    change B + 1 < X x at hx
    change (1 : ℝ) ≤ |X x - ∫ y, X y ∂μ|
    apply le_trans _ (le_abs_self _)
    linarith
  have hp : μ.real {x | B + 1 < X x} ≤ variance X μ :=
    (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hSub).trans hChebReal
  exact hp.trans (original_bounded_energy_variance laws hw hCard θ hB hθ)

theorem excess_energy_bad_probability {F ι : Type*} [Fintype F] [Fintype ι]
    (laws : F → RealEntryLaw) (tags : ι → F) {w : ℕ} (hw : 0 < w) (hCard : Fintype.card ι ≤ w ^ 2)
    (θ : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i, θ i ^ 2 ≤ B) :
    (Measure.pi (fun i => (laws (tags i)).law)).real {x | 1 < excessEnergyAverage w θ x} ≤
      B * familySecondMomentExcess laws w := by
  let μ := Measure.pi (fun i => (laws (tags i)).law)
  have hMark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (excessEnergyAverage_nonneg w θ))
    (original_excess_energy_integrable (fun i => laws (tags i)) w θ) (1 : ℝ)
  simp only [one_mul] at hMark
  have hSub : {x | 1 < excessEnergyAverage w θ x} ⊆ {x | (1 : ℝ) ≤ excessEnergyAverage w θ x} := by
    intro x hx
    change (1 : ℝ) < excessEnergyAverage w θ x at hx
    change (1 : ℝ) ≤ excessEnergyAverage w θ x
    exact le_of_lt hx
  exact ((measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hSub).trans hMark).trans
    (original_excess_energy_expectation laws tags hw hCard θ hB hθ)

def noiseEnergyFailureBudget {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (B : ℝ) (w : ℕ) : ℝ :=
  B ^ 2 / w + B * familySecondMomentExcess laws w

theorem original_noise_energy_probability_bound {F ι : Type*} [Fintype F] [Fintype ι]
    (laws : F → RealEntryLaw) (tags : ι → F) {w : ℕ} (hw : 0 < w) (hCard : Fintype.card ι ≤ w ^ 2)
    (θ : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i, θ i ^ 2 ≤ B) :
    (Measure.pi (fun i => (laws (tags i)).law)).real {x | B + 2 < rawEnergyAverage w θ x} ≤
      noiseEnergyFailureBudget laws B w := by
  let μ := Measure.pi (fun i => (laws (tags i)).law)
  have hSub : {x | B + 2 < rawEnergyAverage w θ x} ⊆
      {x | B + 1 < boundedEnergyAverage w θ x} ∪ {x | 1 < excessEnergyAverage w θ x} := by
    intro x hx
    change B + 2 < rawEnergyAverage w θ x at hx
    rw [rawEnergyAverage_decomposition] at hx
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at h
    linarith
  exact (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hSub).trans
    ((measureReal_union_le _ _).trans (add_le_add
      (bounded_energy_bad_probability (fun i => laws (tags i)) hw hCard θ hB hθ)
      (excess_energy_bad_probability laws tags hw hCard θ hB hθ)))

theorem noiseEnergyFailureBudget_tendsto_zero {F : Type*} [Fintype F]
    (laws : F → RealEntryLaw) (B : ℝ) :
    Tendsto (noiseEnergyFailureBudget laws B) atTop (𝓝 0) := by
  change Tendsto (fun w : ℕ => B ^ 2 / w + B * familySecondMomentExcess laws w) atTop (𝓝 0)
  have hDiv : Tendsto (fun w : ℕ => B ^ 2 / (w : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using hDiv.add (tendsto_const_nhds.mul (familySecondMomentExcess_tendsto_zero laws))

end PeriodicBands
