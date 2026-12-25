module

public import NHBandPoisson.PoissonPrefactorSharpShift
public import NHBandPoisson.PoissonPrefactorTolerance

/-! Arbitrary-accuracy version of (B.7) for every nontrivial
nonnegative mixture of branches. The mixture weights are fixed
throughout the translation. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

/-- For any ε > 0 the bulk drift error is at most ε times the
displacement in blocks, plus a fixed end-layer cost. -/
theorem poisson_equation_B_7_tolerance {δ ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) :
    BranchLogDriftBoundTolerance δ ε :=
  branchLogDriftTolerance_of_fixedDepth hδ hε
    (poisson_fixed_flat_score_tolerance hε δ hδ hδ')

/-- The same bound at every profile encountered along the translation. -/
theorem poisson_section_4_1_mixture_drift_tolerance {δ ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0 < n → n+1 ≤ W^2 →
      ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1),
      ∀ u ∈ Icc (0:ℝ) 1, ∀ y, ProbeScoreSmall W r q u y →
      ∀ p : ℝ, |p| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 1,
      BranchLogDriftTolerance W r j q C ε (y+t • probeRatioShift r j W q p) :=
  branchLogDriftTolerance_along_translation hδ (poisson_equation_B_7_tolerance hδ hδ' hε)

/-- Section 4.1, Step 3, at every point of the displacement from Step 2.
The bound is uniform for every |p| ≤ 1, including the three exponents
in the paper. -/
theorem poisson_section_4_1_drift_tolerance {δ ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0 < n → n+1 ≤ W^2 →
      ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1),
      ∀ u ∈ Icc (0:ℝ) 1, ∀ y, ProbeScoreSmall W r q u y →
      ∀ p : ℝ, |p| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 1, ∀ b : Bool,
      let x := y+t • probeRatioShift r j W q p
      ∃ a : ℝ, HasDerivAt (fun s : ℝ ↦ Real.log (growingDensityPinnedBranchPrefactor
        W r b q (x+s • probeRatioDirection r j))) a 0 ∧
        |a - (openBlockDistance r j:ℝ)/2| ≤ ε * (openBlockDistance r j:ℝ) + C := by
  obtain ⟨C,hC,h⟩ := poisson_section_4_1_mixture_drift_tolerance hδ hδ' hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with W hW n hn hn' q hq r j u hu y hy p hp t ht b
  have hB := hW n hn hn' q hq r j u hu y hy p hp t ht
  cases b
  · simpa only [one_mul,zero_mul,add_zero] using hB 1 0 zero_le_one le_rfl (by norm_num)
  · simpa only [one_mul,zero_mul,zero_add] using hB 0 1 le_rfl zero_le_one (by norm_num)


/-- The derivative and integrated displacement estimates for the logarithm
of the mixture. The end-layer cost carries the full factor |p|/(W α). -/
theorem probe_mixture_shift_tolerance {δ ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0 < n → n+1 ≤ W^2 →
      ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1),
      ∀ u ∈ Icc (0:ℝ) 1, ∀ y, ProbeScoreSmall W r q u y →
      ∀ p : ℝ, |p| ≤ 1 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
      let τ := (openBlockDistance r j:ℝ)/probeRatioScale W q
      let E := |p| * ε * τ + |p| * C / probeRatioScale W q
      let Φ := fun k (t : ℝ) ↦ growingDensityPinnedBranchPrefactor W r k q
        (y+t • probeRatioShift r j W q p)
      let H := fun t : ℝ ↦ Real.log (a*Φ false t + b*Φ true t)
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt H (deriv H t) t ∧ |deriv H t - p*τ/2| ≤ E) ∧
        |H 1 - H 0 - p*τ/2| ≤ E :=
  branchLogDriftTolerance_shift hδ (poisson_equation_B_7_tolerance hδ hδ' hε)

end NHBandPoisson
