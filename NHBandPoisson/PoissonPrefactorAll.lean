module

public import NHBandPoisson.PoissonPrefactorBound

/-! The logarithmic prefactor bound in §4.1 for all paths of 2 to W² blocks.
The interior score estimate applies whenever a bond has depth at least W.
On shorter paths the boundary contribution alone controls the derivative. -/

@[expose] public noncomputable section

open Set Filter

namespace NHBandPoisson

/-- Uniformly for both signs and every tilt of size at most one. -/
theorem poisson_ratio_prefactor_all :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C > 0, ∃ W₀ : ℕ,
    ∀ k n : ℕ, W₀ ≤ k+2 → 0 < n → n+1 ≤ (k+2)^2 →
    ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1),
    ∀ u ∈ Icc (0:ℝ) 1, ∀ y, ProbeScoreSmall (k+2) r q u y →
    ∀ p : ℝ, |p| ≤ 1 → ProbePrefactorSlope k r j q p C y := by
  intro δ hδ hδ'
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (probe_flatTableScore_of_tail poisson_interior_row_tail δ hδ hδ')
  obtain ⟨M,hM⟩ := eventually_probeIncrementScale δ
  refine ⟨120/δ,by positivity,max N (max M ⌈12/δ⌉₊),?_⟩
  intro k n hW hn hn' q hq r j u hu y hy p hp
  cases n with
  | zero => omega
  | succ n =>
    have hw : 12 ≤ δ*((k:ℝ)+2) := by
      have h1 := (Nat.le_ceil (12/δ)).trans
        (Nat.cast_le.mpr (show ⌈12/δ⌉₊ ≤ k+2 by omega))
      rw [mul_comm]
      apply (div_le_iff₀ hδ).mp
      simpa using h1
    obtain ⟨h₂,he,hg,_⟩ := hM (k+2) (by omega)
    refine probe_prefactor_slope_of_flat k r j hδ hq hp hw y ?_
    intro t ht i hi
    have hlen : k+2 ≤ n+1+1 := by
      unfold growingDensityPinBondDepth pathBondDepth at hi
      omega
    have hY := probeRatioProfile_envelope h₂ hn hn' he hg hδ hq hp hu ht r j hy
    have hF := hN (k+2) (by omega) (n+1) hlen hn' q hq r _ hY i hi
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hF

end NHBandPoisson
