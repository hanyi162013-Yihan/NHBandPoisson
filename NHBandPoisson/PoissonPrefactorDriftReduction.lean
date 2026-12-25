module

public import NHBandPoisson.PoissonPrefactorBranchMix
public import NHBandPoisson.PoissonPrefactorSignInterior

/-! Uniform form of the local-to-segment implication in Appendix B.4.
Both signs of the displacement and all mass-independent mixtures are
included. The drift constant is independent of the width. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- The derivative at zero in the direction from j to r.
Taking one coefficient zero selects either individual branch. -/
def BranchLogDrift (W : ℕ) (r j : Fin (n+1)) (q C : ℝ) (y : Fin n → ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 < u+v →
  let Φ := fun b (s : ℝ) ↦ growingDensityPinnedBranchPrefactor W r b q
    (y+s • probeRatioDirection r j)
  ∃ a : ℝ, HasDerivAt (fun s : ℝ ↦ Real.log (u*Φ false s + v*Φ true s)) a 0 ∧
    |a - (openBlockDistance r j:ℝ)/2| ≤ (openBlockDistance r j:ℝ)/32 + C

def BranchLogDriftBound (δ : ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0 < n → n+1 ≤ W^2 →
    ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1), ∀ y : Fin n → ℝ,
    (∀ i, |y i| ≤ 24002/δ * probeIncrementScale W +
      Real.log 20 * probeLayerDecay δ ^ growingDensityPinBondDepth r i) →
    BranchLogDrift W r j q C y

theorem branchLogDrift_of_fixedDepth {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hs : ProbeFixedFlatScore) :
    BranchLogDriftBound δ := by
  obtain ⟨R,hR⟩ := hs δ hδ hδ'
  obtain ⟨M,hM⟩ := probeRatio_width hδ 0
  refine ⟨42*((R:ℝ)+1),by positivity,?_⟩
  filter_upwards [hR,eventually_ge_atTop M] with W hW hw n hn hn' q hq r j y hy u v hu hv huv
  obtain ⟨h₂,hwide,_⟩ := hM W hw
  obtain ⟨k,rfl⟩ : ∃ k, W = k+2 := ⟨W-2,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  push_cast at hwide
  exact probe_branch_mixture_drift k R r j hδ hq hwide y
    (hW (m+1) hn hn' q hq r y hy) hu hv huv

theorem branchLogDrift_along_translation {δ : ℝ} (hδ : 0 < δ) (h : BranchLogDriftBound δ) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0 < n → n+1 ≤ W^2 →
      ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1),
      ∀ u ∈ Icc (0:ℝ) 1, ∀ y, ProbeScoreSmall W r q u y →
      ∀ p : ℝ, |p| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 1,
      BranchLogDrift W r j q C (y+t • probeRatioShift r j W q p) := by
  obtain ⟨C,hC,hB⟩ := h
  obtain ⟨M,hM⟩ := eventually_probeIncrementScale δ
  refine ⟨C,hC,?_⟩
  filter_upwards [hB,eventually_ge_atTop M] with W hb hw n hn hn' q hq r j u hu y hy p hp t ht
  obtain ⟨hW,he,hg,_⟩ := hM W hw
  exact hb n hn hn' q hq r j _ (probeRatioProfile_envelope hW hn hn' he hg hδ hq hp hu ht r j hy)


end NHBandPoisson

