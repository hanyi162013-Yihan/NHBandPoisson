module

public import NHBandPoisson.FlatProfilePowerCovariance

/-! Sequential convergence on arbitrary asymptotically flat block
profiles gives a tolerance independent of the number of blocks. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem exists_flatProfileTolerance_of_sequenceLimit {Y : Type*} [TopologicalSpace Y]
    (F : ∀ L, (Fin L → ℝ) → Y) (y : Y)
    (hLimit : ∀ (L : ℕ → ℕ), (∀ n, 0 < L n) → ∀ m : ∀ n, Fin (L n) → ℝ,
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ j, |(L n : ℝ) * m n j - 1| ≤ ε) →
      Tendsto (fun n ↦ F (L n) (m n)) atTop (𝓝 y))
    {U : Set Y} (hU : U ∈ 𝓝 y) :
    ∃ η > 0, ∀ L : ℕ, 0 < L → ∀ m : Fin L → ℝ,
      (∀ b, |(L : ℝ) * m b - 1| ≤ η) → F L m ∈ U := by
  by_contra hn
  let e (n : ℕ) := (((n + 1 : ℕ) : ℝ))⁻¹
  have he n : 0 < e n := by dsimp [e]; positivity
  have hEx (n : ℕ) : ∃ L : ℕ, ∃ hL : 0 < L, ∃ m : Fin L → ℝ,
      (∀ b, |(L : ℝ) * m b - 1| ≤ e n) ∧ F L m ∉ U := by
    by_contra h
    apply hn
    refine ⟨e n, he n, ?_⟩
    intro L hL m hm
    by_contra hMem
    exact h ⟨L, hL, m, hm, hMem⟩
  choose L hL m hFlat hOut using hEx
  have hGrow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by exact_mod_cast Nat.le_succ n) tendsto_natCast_atTop_atTop
  have heZero : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hGrow
  have hF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j, |(L n : ℝ) * m n j - 1| ≤ ε := by
    intro ε hε
    filter_upwards [heZero.eventually (gt_mem_nhds hε)] with n h n'
    exact (hFlat n n').trans h.le
  obtain ⟨n, h⟩ := ((hLimit L hL m hF).eventually hU).exists
  exact hOut n h

end NHBandPoisson
