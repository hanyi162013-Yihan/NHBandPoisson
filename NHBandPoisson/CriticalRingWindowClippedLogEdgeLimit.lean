module

public import NHBandPoisson.CriticalRingWindowClippedLogEdge

/-! Conditional decoupling of a clipped mass and a microscopic edge
test passes to the normalized expected eigenpair counts. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem eventually_integral_ringWindow_clippedLogEdge_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) {g : ℝ → ℝ} (hg : Measurable g)
    (hgB : ∀ x, |g x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    let a := ∫ x, g x ∂gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal
    ∀ᶠ n in atTop, ∀ left : Bool,
      let P := (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n) :
        Measure (Fin (k n+1) → ℝ))
      |∫ x, ringClippedMassLogEdgeTest ((m n+2:ℕ):ℝ) 0 B g a x ∂P| ≤ ε := by
  intro a
  have h := eventually_uniform_abs_integral_rightPointwise_clippedLogEdge_le
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius hB hC hg hgB hε
  filter_upwards [h,hCount] with n hn hPos left P
  let W := m n+2
  let L := k n+1
  let F := scaledPhysicalBlockMass (W := W) (L := L)
  let G := ringClippedMassLogEdgeTest (W:ℝ) (0:Fin L) B g a
  let c := (2*C)*B
  let H (x : Fin L → ℝ) := G x+c
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ha : |a| ≤ C := abs_integral_nearOriginGaussian_of_bound hgB
  have hF : Measurable F := measurable_scaledPhysicalBlockMass W L
  have hG : Measurable G := measurable_ringClippedMassLogEdgeTest _ _ _ hg _
  have hH : Measurable H := hG.add_const _
  have hGB : ∀ x, |G x| ≤ c := abs_ringClippedMassLogEdgeTest_le _ _ hB hgB ha
  have hCond (z : ℂ) (hz : ‖z‖ ≤ r n) :
      let κ := rightPointwiseEigenlineKernel (m n+1) (k n) z
      (0 ≤ᵐ[κ] H ∘ F) ∧ Integrable (H ∘ F) κ ∧ |(∫ M, H (F M) ∂κ)-c| ≤ ε := by
    intro κ
    let _ : IsMarkovKernel (rightPointwiseEigenlineKernel (m n+1) (k n)) :=
      isMarkovKernel_rightPointwiseEigenlineKernel _ _ (hk n)
    have hI : Integrable (G ∘ F) κ := integrable_of_measurable_abs_le (hG.comp hF) (fun M ↦ hGB (F M))
    refine ⟨ae_of_all _ fun M ↦ ?_,hI.add (integrable_const _),?_⟩
    · change 0 ≤ G (F M)+c
      linarith only [(abs_le.mp (hGB (F M))).1]
    · change |(∫ M, G (F M)+c ∂κ)-c| ≤ ε
      have hEq : (∫ M, G (F M)+c ∂κ) = (∫ M, G (F M) ∂κ)+∫ _M, c ∂κ :=
        integral_add hI (integrable_const _)
      rw [hEq,integral_const,probReal_univ,one_smul,add_sub_cancel_right]
      exact hn z hz
  have hB' := abs_integral_ringWindowMarkProbability_sub_le_of_uniform_rightKernel
    (hk n) (0:Fin L → ℝ) left (hU n) hPos (hSub n) hF hH hc hε.le hCond
  change |(∫ x, G x+c ∂P)-c| ≤ ε at hB'
  have hI : Integrable G P := integrable_of_measurable_abs_le hG hGB
  rw [integral_add hI (integrable_const _),integral_const,probReal_univ,one_smul,add_sub_cancel_right] at hB'
  exact hB'

end NHBandPoisson
