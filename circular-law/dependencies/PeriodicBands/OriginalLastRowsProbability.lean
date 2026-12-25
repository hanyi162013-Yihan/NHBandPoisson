module

public import PeriodicBands.ConcreteLastRows
public import PeriodicBands.InitialPrefixProbability

/-! # The original-law final-row failure bound with all past premises discharged -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem original_last_rows_probability
    {F : Type*} [Fintype F] {laws : F → RealEntryLaw} {ell δ p c C B : ℝ}
    (hFixed : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1)
    (hScalar : WeightedComplexPatternConcentration laws ell c C) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∀ᶠ w : ℕ in atTop, ∀ tags : ℕ → Fin w → F, ∀ θ : ℕ → Fin w → ℝ,
      (∀ n j, ell ≤ θ n j) → (∀ n j, θ n j ^ 2 ≤ B) →
      ∀ D : Matrix (Fin w) (Fin w) ℂ, ∀ q : ℕ, ∀ hq : 4 * q ≤ w,
      (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))).real
        {x | ∃ i : Fin q,
          ‖chronologicalRowResidual (fun m => physicalOriginalRow (w : ℝ) (θ m) (matrixRowSequence D m))
            (finalChronologicalIndex w q i)
            (finiteHistoryPrefix (Nat.succ_le_of_lt (finalChronologicalIndex_lt (by omega) i)) x)‖ <
              c * pastNormalThreshold δ (B + 2) D / Real.sqrt w} ≤
        Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
          Real.exp (-(Real.log (greedyExponentialParameter p) / 4) * w) +
        noiseEnergyFailureBudget laws B w +
        (q : ℝ) * C / Real.sqrt (sparseMinorDimension w) := by
  filter_upwards [hFixed.initial_prefix_minor_probability hδ hp hp1,
    eventually_ge_atTop (1 : ℕ)] with w hInitial hw
  intro tags θ hθ hθB D q hq
  have hqw : q ≤ w := by omega
  have h := hScalar.concrete_last_rows_failure hC hw hqw hδ (by linarith : 0 ≤ B + 2) tags θ hθ D
  apply h.trans
  exact add_le_add (add_le_add
    (hInitial tags θ hθ (matrixRowSequence D) q hq)
    (original_row_array_noise_energy_cutoff laws hw tags θ hB hθB)) le_rfl

end PeriodicBands
