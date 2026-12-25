module

public import PeriodicBands.OriginalChronologicalProbability
public import PeriodicBands.ChronologicalDeterminantCost

/-! # The original-law lower determinant tail from all chronological tests

The exponential determinant event includes singular matrices. In particular
it does not rely on a real logarithm taking the value minus infinity at zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem original_determinant_lower_tail
    {F : Type*} [Fintype F] {laws : F → RealEntryLaw} {ell L δ p a c C B : ℝ}
    (hFixed : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1)
    (hProjection : OriginalOrthogonalRowBound laws ell L a) (ha : 0 < a) (ha1 : a ≤ 1)
    (hScalar : WeightedComplexPatternConcentration laws ell c C) (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∀ᶠ w : ℕ in atTop, ∀ tags : ℕ → Fin w → F, ∀ θ : ℕ → Fin w → ℝ,
      (∀ n j, θ n j ∈ Set.Icc ell L) → (∀ n j, θ n j ^ 2 ≤ B) →
      ∀ D : Matrix (Fin w) (Fin w) ℂ, ∀ q : ℕ, 0 < q → 4 * q ≤ w →
      (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))).real
        {x | ‖Matrix.det (fun i j : Fin w => ((θ i.val j * x i j / Real.sqrt w : ℝ) : ℂ) + D i j)‖ <
          Real.exp (-chronologicalDeterminantCost a c δ (B + 2) * q * ((w : ℝ) + graphLogVolume D))} ≤
        (3 / (1 - Real.exp (-a))) * Real.exp (-a * q) +
        (Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
          Real.exp (-(Real.log (greedyExponentialParameter p) / 4) * w) +
        noiseEnergyFailureBudget laws B w + (q : ℝ) * C / Real.sqrt (sparseMinorDimension w)) := by
  filter_upwards [original_chronological_tests_probability hFixed hδ hp hp1 hProjection ha hScalar hC hB,
    eventually_ge_atTop (1 : ℕ)] with w hProbability hw
  intro tags θ hθ hθB D q hq hqSmall
  classical
  let ν := Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))
  let row := fun m => physicalOriginalRow (w : ℝ) (θ m) (matrixRowSequence D m)
  have hSub : {x : Fin w → Fin w → ℝ |
      ‖Matrix.det (fun i j : Fin w => ((θ i.val j * x i j / Real.sqrt w : ℝ) : ℂ) + D i j)‖ <
        Real.exp (-chronologicalDeterminantCost a c δ (B + 2) * q * ((w : ℝ) + graphLogVolume D))} ⊆
    {x | ∃ i : Fin w, fullChronologicalResidual row x i <
      chronologicalTestScale q a (c * pastNormalThreshold δ (B + 2) D / Real.sqrt w) i} := by
    intro x hx
    by_contra hNo
    have hTests : ∀ i, chronologicalTestScale q a (c * pastNormalThreshold δ (B + 2) D / Real.sqrt w) i ≤
        fullChronologicalResidual row x i := by
      intro i
      by_contra ht
      exact hNo ⟨i, lt_of_not_ge ht⟩
    have hCut := chronological_tests_give_positive_determinant_cutoff hw hq (by omega) ha ha1 hc
      (by linarith : 0 ≤ B + 2) D row x hTests
    have hRows : (fun i j : Fin w => row i.val (x i) j) =
        (fun i j : Fin w => ((θ i.val j * x i j / Real.sqrt w : ℝ) : ℂ) + D i j) := by
      ext i j
      exact (physicalOriginalRow_apply (by exact_mod_cast hw) _ _ _ j).trans
        (by rw [matrixRowSequence_apply])
    rw [hRows] at hCut
    exact not_lt_of_ge hCut hx
  exact (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
    (hProbability tags θ hθ hθB D q hqSmall)

end PeriodicBands
