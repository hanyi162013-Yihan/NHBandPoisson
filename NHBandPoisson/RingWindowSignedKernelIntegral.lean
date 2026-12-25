module

public import NHBandPoisson.RingWindowMarkTotalVariation

/-! Uniform bounds on signed conditional integrals transfer to the
window by using a bounded nonnegative translate of the integrand. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

theorem abs_integral_ringWindowMarkProbability_le_of_uniform_rightKernel
    {Y : Type*} [MeasurableSpace Y] {m k : ℕ} (hk : 4 ≤ k+1)
    (y₀ : Y) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hPos : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    {r : ℝ} (hSub : ∀ z ∈ U, ‖z‖ ≤ r)
    {F : BandMatrix (m+2) (k+1) → Y} (hF : Measurable F)
    {G : Y → ℝ} (hG : Measurable G) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hGB : ∀ y, |G y| ≤ C)
    (hCond : ∀ z : ℂ, ‖z‖ ≤ r →
      |∫ P, G (F P) ∂rightPointwiseEigenlineKernel (m+1) k z| ≤ ε) :
    |∫ y, G y ∂(ringWindowMarkProbability y₀ left U F : Measure Y)| ≤ ε := by
  let H (y : Y) := G y+C
  let P := (ringWindowMarkProbability y₀ left U F : Measure Y)
  have hH : Measurable H := hG.add_const _
  have hKernel (z : ℂ) (hz : ‖z‖ ≤ r) :
      let κ := rightPointwiseEigenlineKernel (m+1) k z
      (0 ≤ᵐ[κ] H ∘ F) ∧ Integrable (H ∘ F) κ ∧ |(∫ M, H (F M) ∂κ)-C| ≤ ε := by
    intro κ
    let _ := isMarkovKernel_rightPointwiseEigenlineKernel (m+1) k hk
    have hI : Integrable (G ∘ F) κ :=
      integrable_of_measurable_abs_le (hG.comp hF) (fun M ↦ hGB (F M))
    refine ⟨ae_of_all _ fun M ↦ ?_,hI.add (integrable_const _),?_⟩
    · change 0 ≤ G (F M)+C
      linarith only [(abs_le.mp (hGB (F M))).1]
    · change |(∫ M, (G ∘ F) M+C ∂κ)-C| ≤ ε
      rw [integral_add hI (integrable_const _),integral_const,probReal_univ,one_smul,add_sub_cancel_right]
      exact hCond z hz
  have h := abs_integral_ringWindowMarkProbability_sub_le_of_uniform_rightKernel
    hk y₀ left hU hPos hSub hF hH hC hε hKernel
  change |(∫ y, G y+C ∂P)-C| ≤ ε at h
  have hI : Integrable G P := integrable_of_measurable_abs_le hG hGB
  rw [integral_add hI (integrable_const _),integral_const,probReal_univ,one_smul,add_sub_cancel_right] at h
  exact h

end NHBandPoisson
