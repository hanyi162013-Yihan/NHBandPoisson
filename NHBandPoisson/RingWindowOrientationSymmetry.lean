module

public import NHBandPoisson.CriticalRingExpectedMassProfileLimit
public import NHBandPoisson.RingWindowMassRotation

/-! Adjoint symmetry identifies left and right expected mark laws
in conjugation-invariant spectral windows, including origin disks. -/

@[expose] public noncomputable section

open MeasureTheory Metric ProbabilityTheory Set

namespace NHBandPoisson

theorem ringWindowMarkIntensity_left_eq_right_conjPreimage {Y : Type*} [MeasurableSpace Y]
    {W L : ℕ} {U : Set ℂ} (hU : MeasurableSet U) {F : BandMatrix W L → Y} (hF : Measurable F) :
    ringWindowMarkIntensity true U F =
      ringWindowMarkIntensity false (Complex.conjCLE ⁻¹' U) F := by
  ext S hS
  rw [ringWindowMarkIntensity_apply true hF hS,ringWindowMarkIntensity_apply false hF hS]
  change leftEigenpairCountingMeasure W L (U ×ˢ (F ⁻¹' S)) =
    rightEigenpairCountingMeasure W L ((Complex.conjCLE ⁻¹' U) ×ˢ (F ⁻¹' S))
  rw [leftEigenpairCountingMeasure_eq_map,Measure.map_apply measurable_conjugateSpectralMark (hU.prod (hF hS))]
  rfl

theorem ringWindowMarkProbability_left_eq_right_conjPreimage {Y : Type*} [MeasurableSpace Y]
    {W L : ℕ} (y₀ : Y) {U : Set ℂ} (hU : MeasurableSet U)
    {F : BandMatrix W L → Y} (hF : Measurable F) :
    ringWindowMarkProbability y₀ true U F =
      ringWindowMarkProbability y₀ false (Complex.conjCLE ⁻¹' U) F := by
  apply ProbabilityMeasure.toMeasure_injective
  change normalizeMeasureOr (Measure.dirac y₀) (ringWindowMarkIntensity true U F) =
    normalizeMeasureOr (Measure.dirac y₀) (ringWindowMarkIntensity false (Complex.conjCLE ⁻¹' U) F)
  rw [ringWindowMarkIntensity_left_eq_right_conjPreimage hU hF]

theorem conjCLE_preimage_originBall (r : ℝ) :
    Complex.conjCLE ⁻¹' ball (0:ℂ) r = ball 0 r := by
  ext z
  simp only [mem_preimage,mem_ball_zero_iff,Complex.conjCLE_apply,Complex.norm_conj]

theorem ringWindowScaledMassProbability_originBall_orientation (W k : ℕ) (r : ℝ) :
    ringWindowScaledMassProbability (W := W) k true (ball 0 r) =
      ringWindowScaledMassProbability (W := W) k false (ball 0 r) := by
  unfold ringWindowScaledMassProbability
  rw [ringWindowMarkProbability_left_eq_right_conjPreimage _ measurableSet_ball
    (measurable_markedRingScaledBlockMassReadout W k),conjCLE_preimage_originBall]

theorem ringWindowPhysicalBlockMassProbability_originBall_orientation (W L : ℕ) (r : ℝ) :
    ringWindowPhysicalBlockMassProbability W L true (ball 0 r) =
      ringWindowPhysicalBlockMassProbability W L false (ball 0 r) := by
  unfold ringWindowPhysicalBlockMassProbability
  rw [ringWindowMarkProbability_left_eq_right_conjPreimage _ measurableSet_ball
    (measurable_scaledPhysicalBlockMass W L),conjCLE_preimage_originBall]

end NHBandPoisson
