module

public import NHBandPoisson.RingWindowMarkProbability

/-! Integrability and bounds on expected sums pass to the
normalized window mark distribution. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem integrable_and_integral_ringWindowMarkProbability_le
    {Y : Type*} [MeasurableSpace Y] {W L : ℕ} (y₀ : Y) (left : Bool)
    {U : Set ℂ} (hU : MeasurableSet U)
    (hPos : 0 < (expectedSpectrum (matrixLaw W L)).real U)
    {F : BandMatrix W L → Y} (hF : Measurable F) {G : Y → ℝ} (hG : Measurable G)
    (hI : IntegrableOn (G ∘ F ∘ Prod.snd) (U ×ˢ univ) (orientedRingEigenpairCountingMeasure W L left))
    {C : ℝ}
    (hB : (∫ p in U ×ˢ univ, G (F p.2) ∂orientedRingEigenpairCountingMeasure W L left) ≤
      C*(expectedSpectrum (matrixLaw W L)).real U) :
    let P := (ringWindowMarkProbability y₀ left U F : Measure Y)
    Integrable G P ∧ (∫ x, G x ∂P) ≤ C := by
  intro P
  let ρ := ringWindowMarkIntensity left U F
  let c := expectedSpectrum (matrixLaw W L) U
  let : IsFiniteMeasure ρ := by unfold ρ ringWindowMarkIntensity; infer_instance
  have he : c • P = ρ := expectedSpectrum_smul_ringWindowMarkProbability y₀ left hU hF
  have hMass : ρ univ = c := ringWindowMarkIntensity_univ left hU hF
  have hTop : c ≠ ⊤ := hMass ▸ measure_ne_top ρ univ
  have hNZ : c ≠ 0 := by
    intro h
    have h' : 0 < c.toReal := hPos
    rw [h,ENNReal.toReal_zero] at h'
    exact lt_irrefl 0 h'
  have hρ : Integrable G ρ := by
    unfold ρ ringWindowMarkIntensity
    exact (integrable_map_measure hG.aestronglyMeasurable (hF.comp measurable_snd).aemeasurable).mpr hI
  have hIP : Integrable G P := (integrable_smul_measure hNZ hTop).mp (he.symm ▸ hρ)
  have hE := integral_ringWindowMark_eq_mass_mul y₀ left hU hF hG
  rw [hE,mul_comm C] at hB
  exact ⟨hIP,le_of_mul_le_mul_left hB hPos⟩

end NHBandPoisson
