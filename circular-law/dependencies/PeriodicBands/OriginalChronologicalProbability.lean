module

public import PeriodicBands.OriginalLastRowsProbability
public import PeriodicBands.ChronologicalFirstRows
public import PeriodicBands.FullChronologicalResidual

/-! # All chronological row tests on the original full array -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem original_chronological_tests_probability
    {F : Type*} [Fintype F] {laws : F → RealEntryLaw} {ell L δ p a c C B : ℝ}
    (hFixed : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1)
    (hProjection : OriginalOrthogonalRowBound laws ell L a) (ha : 0 < a)
    (hScalar : WeightedComplexPatternConcentration laws ell c C) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∀ᶠ w : ℕ in atTop, ∀ tags : ℕ → Fin w → F, ∀ θ : ℕ → Fin w → ℝ,
      (∀ n j, θ n j ∈ Set.Icc ell L) → (∀ n j, θ n j ^ 2 ≤ B) →
      ∀ D : Matrix (Fin w) (Fin w) ℂ, ∀ q : ℕ, 4 * q ≤ w →
      (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))).real
        {x | ∃ i : Fin w,
          fullChronologicalResidual (fun m => physicalOriginalRow (w : ℝ) (θ m) (matrixRowSequence D m)) x i <
            chronologicalTestScale q a (c * pastNormalThreshold δ (B + 2) D / Real.sqrt w) i} ≤
        (3 / (1 - Real.exp (-a))) * Real.exp (-a * q) +
        (Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
          Real.exp (-(Real.log (greedyExponentialParameter p) / 4) * w) +
        noiseEnergyFailureBudget laws B w + (q : ℝ) * C / Real.sqrt (sparseMinorDimension w)) := by
  filter_upwards [original_last_rows_probability hFixed hδ hp hp1 hScalar hC hB,
    eventually_ge_atTop (1 : ℕ)] with w hLast hw
  intro tags θ hθ hθB D q hq
  classical
  have hqw : q ≤ w := by omega
  let ν := Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))
  let row := fun m => physicalOriginalRow (w : ℝ) (θ m) (matrixRowSequence D m)
  let b := c * pastNormalThreshold δ (B + 2) D / Real.sqrt w
  let E₁ : Set (Fin w → Fin w → ℝ) := {x | ∃ n : Fin (w - q),
    fullChronologicalResidual row x (n.castLE (Nat.sub_le w q)) <
      a * Real.sqrt (((w - n.val : ℕ) : ℝ) / w)}
  let E₂ : Set (Fin w → Fin w → ℝ) := {x | ∃ j : Fin q,
    fullChronologicalResidual row x ⟨finalChronologicalIndex w q j, finalChronologicalIndex_lt hqw j⟩ < b}
  have hFirst : ν.real E₁ ≤ (3 / (1 - Real.exp (-a))) * Real.exp (-a * q) :=
    hProjection.first_rows_failure_probability ha hw tags θ hθ (matrixRowSequence D) hqw
  have hFinal := hLast tags θ (fun n j => (hθ n j).1) hθB D q hq
  have hFinal' : ν.real E₂ ≤
      Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
        Real.exp (-(Real.log (greedyExponentialParameter p) / 4) * w) +
      noiseEnergyFailureBudget laws B w + (q : ℝ) * C / Real.sqrt (sparseMinorDimension w) := hFinal
  have hSub : {x | ∃ i : Fin w, fullChronologicalResidual row x i < chronologicalTestScale q a b i} ⊆ E₁ ∪ E₂ := by
    rintro x ⟨i, hi⟩
    by_cases hf : i.val < w - q
    · apply Or.inl
      refine ⟨⟨i.val, hf⟩, ?_⟩
      have heq : (⟨i.val, hf⟩ : Fin (w - q)).castLE (Nat.sub_le w q) = i := Fin.ext rfl
      rw [heq]
      simpa only [chronologicalTestScale, hf, ite_true, chronologicalBaseScale] using hi
    · apply Or.inr
      have hj : i.val - (w - q) < q := by omega
      let j : Fin q := ⟨i.val - (w - q), hj⟩
      refine ⟨j, ?_⟩
      have heq : (⟨finalChronologicalIndex w q j, finalChronologicalIndex_lt hqw j⟩ : Fin w) = i := by
        apply Fin.ext
        dsimp [finalChronologicalIndex, j]
        omega
      change fullChronologicalResidual row x ⟨finalChronologicalIndex w q j, finalChronologicalIndex_lt hqw j⟩ < b
      rw [heq]
      simpa only [chronologicalTestScale, hf, ite_false] using hi
  exact (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
    ((measureReal_union_le E₁ E₂).trans (add_le_add hFirst hFinal'))

end PeriodicBands
