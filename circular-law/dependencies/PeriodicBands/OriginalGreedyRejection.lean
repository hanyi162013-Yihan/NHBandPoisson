module

public import PeriodicBands.GreedyProjectionDeficit
public import PeriodicBands.OriginalRowProjectionSmallBall
public import PeriodicBands.GreedyDeficitTail

/-! # Instantiating the adaptive rejection bound for actual original rows

The entries within each row and the different rows use their original
independent laws. Shifts and positive scale profiles may be nonidentical.
-/

@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem FixedEntryConcentration.original_greedy_conditional_rejection
    {F : Type*} {laws : F → RealEntryLaw} {ell δ p : ℝ}
    (hSmall : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ)
    {k : ℕ} (hk : 0 < k) (tags : ℕ → Fin k → F)
    (θ : ℕ → Fin k → ℝ) (hθ : ∀ n j, ell ≤ θ n j) (b : ℕ → Fin k → ℂ) :
    GreedyConditionalRejectionBound (fun n => Measure.pi (fun j => (laws (tags n j)).law)) k
      (greedyRowRejected (δ / k) (fun n => originalAffineRow (θ n) (b n))) p := by
  intro n
  apply ae_of_all
  intro x
  have hτ : 0 < δ / (k : ℝ) := div_pos hδ (by exact_mod_cast hk)
  let row := fun n => originalAffineRow (θ n) (b n)
  let Q := greedyProjectionHistory (δ / k) row n x
  have hQ : IsStarProjection Q := greedyProjectionHistory_is_projection hτ row n x
  have h := hSmall.orthogonal_projection_smallBall hk (tags n) (θ n) (hθ n) (b n) (1 - Q) hQ.one_sub
  have hRes (z : Fin k → ℝ) :
      greedyProjectionResidual Q (row n z) = (1 - Q) (row n z) := rfl
  have hDim := greedyProjectionHistory_complement_finrank hτ row n x
  change Module.finrank ℂ (1 - Q).range = _ at hDim
  rw [hDim] at h
  change (Measure.pi (fun j => (laws (tags n j)).law)).real
    {z | decide (‖greedyProjectionResidual Q (row n z)‖ < δ / k) = true} ≤ _
  simpa only [decide_eq_true_eq, hRes] using h

theorem FixedEntryConcentration.original_greedy_deficit_exponential
    {F : Type*} {laws : F → RealEntryLaw} {ell δ p : ℝ}
    (hSmall : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1)
    {k : ℕ} (hk : 0 < k) (tags : ℕ → Fin k → F)
    (θ : ℕ → Fin k → ℝ) (hθ : ∀ n j, ell ≤ θ n j) (b : ℕ → Fin k → ℂ) (m : ℕ) :
    (Measure.pi (fun i : Fin (k + m) => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | 0 < greedyDeficitState k
        (greedyRowRejected (δ / k) (fun n => originalAffineRow (θ n) (b n))) (k + m) x} ≤
      Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
        Real.exp (-Real.log (greedyExponentialParameter p) * m) := by
  exact greedy_deficit_failure_exponential _ k _
    (greedyRowRejected_measurable _ _ (fun n => (originalAffineRow_continuous (θ n) (b n)).measurable))
    hp hp1 (hSmall.original_greedy_conditional_rejection hδ hk tags θ hθ b) m

theorem FixedEntryConcentration.original_greedy_full_projection_exponential
    {F : Type*} {laws : F → RealEntryLaw} {ell δ p : ℝ}
    (hSmall : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1)
    {k : ℕ} (hk : 0 < k) (tags : ℕ → Fin k → F)
    (θ : ℕ → Fin k → ℝ) (hθ : ∀ n j, ell ≤ θ n j) (b : ℕ → Fin k → ℂ) (m : ℕ) :
    (Measure.pi (fun i : Fin (k + m) => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | greedyProjectionHistory (δ / k) (fun n => originalAffineRow (θ n) (b n)) (k + m) x ≠ 1} ≤
      Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
        Real.exp (-Real.log (greedyExponentialParameter p) * m) := by
  have hτ : 0 < δ / (k : ℝ) := div_pos hδ (by exact_mod_cast hk)
  have hSet : {x | greedyProjectionHistory (δ / k) (fun n => originalAffineRow (θ n) (b n)) (k + m) x ≠ 1} =
      {x | 0 < greedyDeficitState k (greedyRowRejected (δ / k)
        (fun n => originalAffineRow (θ n) (b n))) (k + m) x} := by
    ext x
    simp only [Set.mem_setOf_eq]
    rw [ne_eq, greedyProjectionHistory_full_iff_deficit_zero hτ]
    exact Nat.pos_iff_ne_zero.symm
  rw [hSet]
  exact hSmall.original_greedy_deficit_exponential hδ hp hp1 hk tags θ hθ b m

end PeriodicBands
