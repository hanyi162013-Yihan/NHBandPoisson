module

public import PoissonAtOrigin
public import NHBandPoisson.UniformFiniteDensityRate

/-! The uniform lower bound also holds in every finite periodic box
beyond the logarithmic length threshold. -/

@[expose] public section

namespace NHBandPoisson

theorem proposition4_6_bulkLower {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ c>0, ∃ A>0,
      (∀ W : ℕ, 0<W → ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z) ∧
      (∀ W ℓ : ℕ, 0<W → A*(W:ℝ)^2*Real.log (2*(W:ℝ))≤((W*ℓ:ℕ):ℝ) →
        ∀ z∈bulk δ, c/2≤(finiteRingDensity W ℓ z).toReal) := by
  obtain ⟨c,hc,hB⟩ := exists_bulkMeanDensityLimit_lower hδ hδ'
  obtain ⟨A,hA,hR⟩ := exists_uniform_finiteRingDensity_rate_at_logScale hδ hδ'
    (show 0<c/2 by positivity)
  refine ⟨c,hc,A,hA,?_,?_⟩
  · exact fun W hW z hz ↦ hB W hW z hz
  · intro W ℓ hW hL z hz
    have h := (abs_le.mp (hR W ℓ hW hL z hz)).1
    linarith only [h,hB W hW z hz]

end NHBandPoisson
