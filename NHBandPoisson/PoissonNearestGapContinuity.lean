module

public import NHBandPoisson.PoissonNearestGapCoordinateLaw
public import NHBandPoisson.NearestCompactPreferenceBoundary

/-! The polar gap readout is continuous almost surely under the
distinct-nearest Poisson law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem continuousAt_nearestPairGapCoordinates (r : ℝ) {z : ℂ × ℂ}
    (hz₁ : z.1 ∈ Complex.slitPlane) (hz₂ : z.2 ∈ Complex.slitPlane) :
    ContinuousAt (nearestPairGapCoordinates r) z := by
  have hp₁ : ContinuousAt (Complex.polarCoord : ℂ → ℝ × ℝ) z.1 :=
    Complex.polarCoord.continuousOn_toFun.continuousAt (Complex.polarCoord.open_source.mem_nhds hz₁)
  have hp₂ : ContinuousAt (Complex.polarCoord : ℂ → ℝ × ℝ) z.2 :=
    Complex.polarCoord.continuousOn_toFun.continuousAt (Complex.polarCoord.open_source.mem_nhds hz₂)
  have h₁ : ContinuousAt (fun w : ℂ × ℂ ↦ Complex.polarCoord w.1) z :=
    hp₁.comp continuous_fst.continuousAt
  have h₂ : ContinuousAt (fun w : ℂ × ℂ ↦ Complex.polarCoord w.2) z :=
    hp₂.comp continuous_snd.continuousAt
  unfold nearestPairGapCoordinates
  exact h₁.prodMk (((h₂.fst.sub h₁.fst).div_const r).prodMk h₂.snd)

theorem ae_volume_mem_complexSlitPlane :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Complex.slitPlane := by
  have h : ∀ᵐ z ∂(volume : Measure ℂ), z.im ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    have h₀ := volume_complex_realLinearLevel_eq_zero 0 1 0 (Or.inr one_ne_zero)
    simpa only [zero_mul, one_mul, zero_add] using h₀
  exact h.mono fun _ hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inr hz)

theorem ae_continuousAt_nearestPairGapCoordinates_of_distinct (a b : ℂ) (r : ℝ) :
    ∀ᵐ p ∂law, p ∈ distinctNearestPairEvent a b → ContinuousAt (nearestPairGapCoordinates r) (nearestPairAt a b p) := by
  let D := distinctNearestPairEvent a b
  let ν := (volume : Measure (ℂ × ℂ)).withDensity
    (fun z ↦ ENNReal.ofReal (distinctNearestPairDensity a b z))
  have hMP : MeasurePreserving (nearestPairAt a b) (law.restrict D) ν :=
    ⟨measurable_nearestPairAt a b, map_restrict_law_distinctNearestPair_eq_withDensity a b⟩
  have h : ∀ᵐ z ∂(volume : Measure (ℂ × ℂ)), z.1 ∈ Complex.slitPlane ∧ z.2 ∈ Complex.slitPlane := by
    rw [Measure.volume_eq_prod]
    exact ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℂ))).ae ae_volume_mem_complexSlitPlane).and
      ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℂ))).ae ae_volume_mem_complexSlitPlane)
  apply (ae_restrict_iff' (measurableSet_distinctNearestPairEvent a b)).mp
  exact (hMP.quasiMeasurePreserving.ae (h.filter_mono (withDensity_absolutelyContinuous _ _).ae_le)).mono fun _ h ↦
    continuousAt_nearestPairGapCoordinates r h.1 h.2

end NHBandPoisson.PlanarPoissonSample
