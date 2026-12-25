module

public import NHBandPoisson.PoissonPrefactorDriftReduction
public import NHBandPoisson.PoissonPrefactorSignFlat

/-! The unscaled logarithmic prefactor estimate (B.7), at each of the
profiles used in §4.1. The estimates hold for both branches and any
nontrivial nonnegative mixture whose weights do not depend on y. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- Uniformity over all pins, both orientations and all paths up to W² blocks. -/
theorem poisson_equation_B_7 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    BranchLogDriftBound δ :=
  branchLogDrift_of_fixedDepth hδ hδ' poisson_fixed_flat_score

/-- Section 4.1, Step 3, at every point of the displacement from Step 2.
The bound is uniform for every |p| ≤ 1, including the three exponents
in the paper. -/
theorem poisson_section_4_1_drift {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0 < n → n+1 ≤ W^2 →
      ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1),
      ∀ u ∈ Icc (0:ℝ) 1, ∀ y, ProbeScoreSmall W r q u y →
      ∀ p : ℝ, |p| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 1, ∀ b : Bool,
      let x := y+t • probeRatioShift r j W q p
      ∃ a : ℝ, HasDerivAt (fun s : ℝ ↦ Real.log (growingDensityPinnedBranchPrefactor
        W r b q (x+s • probeRatioDirection r j))) a 0 ∧
        |a - (openBlockDistance r j:ℝ)/2| ≤ (openBlockDistance r j:ℝ)/32 + C := by
  obtain ⟨C,hC,h⟩ := branchLogDrift_along_translation hδ (poisson_equation_B_7 hδ hδ')
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with W hW n hn hn' q hq r j u hu y hy p hp t ht b
  have hB := hW n hn hn' q hq r j u hu y hy p hp t ht
  cases b
  · simpa only [one_mul,zero_mul,add_zero] using hB 1 0 zero_le_one le_rfl (by norm_num)
  · simpa only [one_mul,zero_mul,zero_add] using hB 0 1 le_rfl zero_le_one (by norm_num)


end NHBandPoisson

