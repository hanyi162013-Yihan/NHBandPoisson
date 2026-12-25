module

public import NHBandPoisson.CrossoverWeightedPathNormalization

/-! Compact phase-weighted path tests combine with a nonzero finite
positive path limit, with the positive mass carried in the limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace NHBandPoisson

set_option maxHeartbeats 5200000 in
theorem tendsto_integral_crossoverFinitePath_jointWeightedTests
    {X Y : Type*} [Nonempty X] [MetricSpace X] [MetricSpace Y]
    [SecondCountableTopology X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Ω Λ : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] [∀ n,MeasurableSpace (Λ n)]
    [∀ n,Nonempty (Λ n)]
    (μ : ∀ n,Measure (Λ n)) (r : ∀ n,Λ n→X) (hr : ∀ n,Measurable (r n))
    (hFin : ∀ᶠ n in atTop,μ n univ<⊤) {A : FiniteMeasure X} (hA : A≠0)
    (hTests : ∀ f : X→ᵇℂ,Tendsto (fun n ↦ ∫ x,f (r n x) ∂μ n) atTop
      (𝓝 (∫ x,f x ∂(A:Measure X))))
    (ν : ∀ n,Measure (Ω n)) (ν₀ : Measure Y)
    (p : ∀ n,Ω n→Y) (hp : ∀ n,Measurable (p n))
    (w : ∀ n,Ω n→ℂ) (hw : ∀ n,Measurable (w n))
    (w₀ : Y→ℂ) (hw₀ : Measurable w₀) (hI₀ : Integrable w₀ ν₀)
    {C : ℝ} (hC : 0≤C)
    (hI : ∀ᶠ n in atTop,Integrable (w n) (ν n) ∧ (∫ y,‖w n y‖ ∂ν n)≤C)
    (hTight : ∀ ε>0,∃ K : Set Y,IsCompact K ∧
      ∀ᶠ n in atTop,(∫ y in (p n) ⁻¹' Kᶜ,‖w n y‖ ∂ν n)≤ε)
    (hWeak : ∀ g : Y→ᵇℂ,Tendsto (fun n ↦ ∫ y,w n y*g (p n y) ∂ν n) atTop
      (𝓝 (∫ y,w₀ y*g y ∂ν₀)))
    (f : (X×Y)→ᵇℂ) :
    Tendsto (fun n ↦ ∫ x,(∫ y,w n y*f (r n x,p n y) ∂ν n) ∂μ n) atTop
      (𝓝 (∫ x,(∫ y,w₀ y*f (x,y) ∂ν₀) ∂(A:Measure X))) := by
  obtain ⟨P,hP,hMass,hIntegral⟩ := exists_crossoverNormalizedPathMeasure_of_finite_tests μ r hr hFin hA hTests
  have hJ := tendsto_integral_crossoverSource_jointWeightedTests hP ν ν₀ p hp w hw w₀ hw₀ hI₀ hC hI hTight hWeak f
  have hM := (Complex.continuous_ofReal.continuousAt.tendsto.comp hMass).mul hJ
  have hLimit :
      (∫ x,(∫ y,w₀ y*f (x,y) ∂ν₀) ∂(A:Measure X)) =
        ((A.mass:ℝ):ℂ)*(∫ x,(∫ y,w₀ y*f (x,y) ∂ν₀) ∂(A.normalize:Measure X)) := by
    conv_lhs => rw [congrArg (fun Q : FiniteMeasure X ↦ (Q:Measure X)) A.self_eq_mass_smul_normalize]
    change (∫ x,(∫ y,w₀ y*f (x,y) ∂ν₀) ∂((A.mass:ℝ≥0∞) • (A.normalize:Measure X)))=_
    rw [integral_smul_measure,ENNReal.coe_toReal,Complex.real_smul]
  rw [← hLimit] at hM
  refine hM.congr' ?_
  filter_upwards [hIntegral,hI] with n hn hIn
  let J (x : X) := ∫ y,w n y*f (x,p n y) ∂ν n
  have hJn : Measurable J :=
    (continuous_crossoverSource_weightedSlice (ν n) (p n) (hp n) (w n) (hw n) hIn.1 f).measurable
  exact (hn J hJn).symm

end NHBandPoisson
