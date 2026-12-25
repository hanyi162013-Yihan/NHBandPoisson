module

public import NHBandPoisson.PoissonTiltMixture

/-! The remaining Section 4.1 input is a deterministic estimate on the
potential and the logarithmic prefactor along the translated segment.
The tilted mass bound is supplied by the Gibbs argument. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- The two slope bounds of Section 4.1, Step 3, in the marginal
coordinates. The exceptional coefficient is q(1-u) at r. -/
def PoissonRatioDirectionalBounds : Prop :=
  ∀ δ : ℝ,0 < δ → δ < 1 → ∃ C > 0, ∃ W₀ : ℕ,
    ∀ k n : ℕ, W₀ ≤ k+2 → k+2 ≤ n+1 → n+1 ≤ (k+2)^2 →
    ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1),
    ∀ u ∈ Icc (0:ℝ) 1, ∀ y, ProbeScoreSmall (k+2) r q u y →
      ProbeRatioSlopes k r j q (1/2) C y ∧
      (openBlockDistance r j ≤ k+2 → ProbeRatioSlopes k r j q (-1/2) C y)

theorem poissonRatioTypical_of_directional (h : PoissonRatioDirectionalBounds) : PoissonRatioTypical := by
  intro δ hδ hδ'
  obtain ⟨C,hC,N,hN⟩ := h δ hδ hδ'
  obtain ⟨M,hM⟩ := probeRatio_width hδ C
  refine ⟨C,hC,max 45 (max N M),?_⟩
  intro k n hw hn hn' q hq r j
  have hW : 45≤k+2 := by omega
  have hn0 : 0<n := by omega
  have hwide := (hM (k+2) (by omega)).2.1
  have hS := hN k n (by omega) hn hn' q hq r j
  have hG := (isClosed_probeScoreSet (k+2) r q).measurableSet
  constructor
  · refine ⟨_,hG,probeTiltTest_half_mass k hW hn0 r j hδ hq hwide (by norm_num),?_⟩
    rintro y ⟨u,hu,hy⟩
    exact (hS u hu y hy).1
  · intro hd
    refine ⟨_,hG,probeTiltTest_half_mass k hW hn0 r j hδ hq hwide (by norm_num),?_⟩
    rintro y ⟨u,hu,hy⟩
    exact (hS u hu y hy).2 hd

theorem poisson_path_ratios_of_directional (h : PoissonRatioDirectionalBounds) :
    PoissonOpenRatioDecay ∧ PoissonOpenLocalInverseRatio :=
  ⟨poissonOpenRatioDecay_of_typical (poissonRatioTypical_of_directional h),
    poissonOpenLocalInverseRatio_of_typical (poissonRatioTypical_of_directional h)⟩

theorem poisson_lemma7_1_of_directional (h : PoissonRatioDirectionalBounds) :
    PoissonOpenDerivativeMean ∧ PoissonOpenDerivativeTail :=
  poisson_lemma7_1_of_typical (poissonRatioTypical_of_directional h)

end NHBandPoisson

