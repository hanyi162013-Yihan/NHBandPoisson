module

public import PeriodicBands.GreedyAcceptedFrame
public import PeriodicBands.AcceptedRowDeterminant
public import PeriodicBands.FiniteFamilyGreedyRows

/-! # Quantitative original-law row minors from the completed greedy process -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def HasLargeRowMinor {n k : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin k) ℂ) : Prop :=
  ∃ c : Fin k → Fin n, Function.Injective c ∧ τ ^ k ≤ ‖(A.submatrix c id).det‖

theorem greedy_full_has_large_row_minor {Ω : Type*} {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin k)) (n : ℕ) (x : Fin n → Ω)
    (hFull : greedyProjectionHistory τ row n x = 1) :
    HasLargeRowMinor τ (fun i j => (row i.val (x i)) j) := by
  obtain ⟨f⟩ := greedyProjectionHistory_full_accepted_frame hτ row n x hFull
  exact ⟨f.selection, f.selection_injective, f.determinant_lower_bound hτ.le⟩

theorem FixedEntryConcentration.original_large_row_minor_exponential
    {F : Type*} {laws : F → RealEntryLaw} {ell δ p : ℝ}
    (hSmall : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1)
    {k : ℕ} (hk : 0 < k) (tags : ℕ → Fin k → F)
    (θ : ℕ → Fin k → ℝ) (hθ : ∀ n j, ell ≤ θ n j) (b : ℕ → Fin k → ℂ) (m : ℕ) :
    (Measure.pi (fun i : Fin (k + m) => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | ¬HasLargeRowMinor (δ / k) (fun i j => ((θ i.val j * x i j : ℝ) : ℂ) + b i.val j)} ≤
      Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
        Real.exp (-Real.log (greedyExponentialParameter p) * m) := by
  apply (measureReal_mono (h₂ := measure_ne_top _ _) ?_).trans
    (hSmall.original_greedy_full_projection_exponential hδ hp hp1 hk tags θ hθ b m)
  intro x hx hFull
  exact hx (greedy_full_has_large_row_minor (div_pos hδ (by exact_mod_cast hk))
    (fun n => originalAffineRow (θ n) (b n)) (k + m) x hFull)

theorem finite_family_original_large_row_minor {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {ell : ℝ} (hell : 0 < ell) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ k : ℕ, 0 < k → ∀ tags : ℕ → Fin k → F, ∀ θ : ℕ → Fin k → ℝ,
      (∀ n j, ell ≤ θ n j) → ∀ b : ℕ → Fin k → ℂ, ∀ m : ℕ,
      (Measure.pi (fun i : Fin (k + m) => Measure.pi (fun j => (laws (tags i.val j)).law))).real
        {x | ¬HasLargeRowMinor (δ / k) (fun i j => ((θ i.val j * x i j : ℝ) : ℂ) + b i.val j)} ≤
          C * Real.exp (-c * m) := by
  obtain ⟨δ, p, hδ, hp, hp1, hSmall⟩ := finite_family_weighted_fixed_radius_concentration laws hell
  refine ⟨δ, Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) *
    (p / (1 - p))), Real.log (greedyExponentialParameter p), hδ, Real.exp_pos _,
    Real.log_pos (greedyExponentialParameter_bounds hp hp1).1, ?_⟩
  intro k hk tags θ hθ b m
  exact FixedEntryConcentration.original_large_row_minor_exponential hSmall hδ hp hp1 hk tags θ hθ b m

end PeriodicBands
