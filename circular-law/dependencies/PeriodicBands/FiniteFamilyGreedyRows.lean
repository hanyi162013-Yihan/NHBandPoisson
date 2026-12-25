module

public import PeriodicBands.OriginalGreedyRejection
public import PeriodicBands.FiniteFamilyFixedRadius

/-! # Uniform original-law exponential completion of the greedy row process -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem finite_family_original_greedy_rows {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {ell : ℝ} (hell : 0 < ell) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ k : ℕ, 0 < k → ∀ tags : ℕ → Fin k → F, ∀ θ : ℕ → Fin k → ℝ,
      (∀ n j, ell ≤ θ n j) → ∀ b : ℕ → Fin k → ℂ, ∀ m : ℕ,
      (Measure.pi (fun i : Fin (k + m) => Measure.pi (fun j => (laws (tags i.val j)).law))).real
        {x | greedyProjectionHistory (δ / k) (fun n => originalAffineRow (θ n) (b n)) (k + m) x ≠ 1} ≤
          C * Real.exp (-c * m) := by
  obtain ⟨δ, p, hδ, hp, hp1, hSmall⟩ := finite_family_weighted_fixed_radius_concentration laws hell
  refine ⟨δ, Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) *
    (p / (1 - p))), Real.log (greedyExponentialParameter p), hδ, Real.exp_pos _,
    Real.log_pos (greedyExponentialParameter_bounds hp hp1).1, ?_⟩
  intro k hk tags θ hθ b m
  exact FixedEntryConcentration.original_greedy_full_projection_exponential hSmall
    hδ hp hp1 hk tags θ hθ b m

end PeriodicBands
