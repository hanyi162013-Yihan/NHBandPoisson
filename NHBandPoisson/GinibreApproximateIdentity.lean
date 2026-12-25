module

public import NHBandPoisson.GinibreClosureSmoothing

/-! Normalized restrictions to shrinking neighborhoods approximate a point mass. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

variable {X : Type*} [MeasurableSpace X]

def ginibreRestrictionDensity (μ : Measure X) (s : Set X) : X → ℝ≥0∞ :=
  s.indicator (fun _ ↦ (μ s)⁻¹)

theorem measurable_ginibreRestrictionDensity (μ : Measure X) {s : Set X}
    (hs : MeasurableSet s) : Measurable (ginibreRestrictionDensity μ s) :=
  measurable_const.indicator hs

theorem measure_ginibreRestrictionDensity (μ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    μ.withDensity (ginibreRestrictionDensity μ s) = (μ s)⁻¹ • μ.restrict s := by
  rw [ginibreRestrictionDensity,withDensity_indicator hs,withDensity_const]

theorem isProbabilityMeasure_ginibreRestrictionDensity (μ : Measure X) {s : Set X} (hs : MeasurableSet s)
    (h₀ : μ s≠0) (h₁ : μ s≠⊤) : IsProbabilityMeasure (μ.withDensity (ginibreRestrictionDensity μ s)) := by
  constructor
  rw [measure_ginibreRestrictionDensity μ hs,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,smul_eq_mul,ENNReal.inv_mul_cancel h₀ h₁]

theorem tendsto_lintegral_ginibreRestrictionDensity [TopologicalSpace X]
    (μ : Measure X) (s : ℕ → Set X) (x₀ : X)
    (hs : ∀ j, MeasurableSet (s j)) (h₀ : ∀ j, μ (s j)≠0) (h₁ : ∀ j, μ (s j)≠⊤)
    (hNear : ∀ U ∈ 𝓝 x₀, ∀ᶠ j in atTop, s j ⊆ U)
    (f : X → ℝ≥0∞) (hf : Continuous f) :
    Tendsto (fun j ↦ ∫⁻ x, f x ∂μ.withDensity (ginibreRestrictionDensity μ (s j)))
      atTop (𝓝 (f x₀)) := by
  let m (j : ℕ) := μ.withDensity (ginibreRestrictionDensity μ (s j))
  have hMass (j : ℕ) : IsProbabilityMeasure (m j) :=
    isProbabilityMeasure_ginibreRestrictionDensity μ (hs j) (h₀ j) (h₁ j)
  have hSupport (j : ℕ) : ∀ᵐ x ∂m j, x ∈ s j := by
    rw [show m j=(μ (s j))⁻¹ • μ.restrict (s j) from measure_ginibreRestrictionDensity μ (hs j)]
    exact (ae_restrict_mem (hs j)).filter_mono (Measure.smul_absolutelyContinuous (c:=(μ (s j))⁻¹)).ae_le
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hab,hbf⟩ := exists_between ha
    have hN : f ⁻¹' Ioi b ∈ 𝓝 x₀ := hf.continuousAt (Ioi_mem_nhds hbf)
    filter_upwards [hNear _ hN] with j hj
    let : IsProbabilityMeasure (m j) := hMass j
    have hL : (∫⁻ _x, b ∂m j)≤∫⁻ x, f x ∂m j := by
      apply lintegral_mono_ae
      filter_upwards [hSupport j] with x hx
      exact (show b<f x from hj hx).le
    rw [lintegral_const,measure_univ,mul_one] at hL
    exact hab.trans_le hL
  · intro a ha
    obtain ⟨b,hfb,hba⟩ := exists_between ha
    have hN : f ⁻¹' Iio b ∈ 𝓝 x₀ := hf.continuousAt (Iio_mem_nhds hfb)
    filter_upwards [hNear _ hN] with j hj
    let : IsProbabilityMeasure (m j) := hMass j
    have hL : (∫⁻ x, f x ∂m j)≤∫⁻ _x, b ∂m j := by
      apply lintegral_mono_ae
      filter_upwards [hSupport j] with x hx
      exact (show f x<b from hj hx).le
    rw [lintegral_const,measure_univ,mul_one] at hL
    exact hL.trans_lt hba

end NHBandPoisson
