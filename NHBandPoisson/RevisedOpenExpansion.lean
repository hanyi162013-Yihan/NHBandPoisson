module

public import NHBandPoisson.RevisedOpenDirectSum

/-! Open-path column formula (C.5) for the spectral insertion and each
separate mark, at every positive profile and before any truncation. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {W n k : ℕ} {μ : Fin (n+1) → ℝ}

theorem forced_moment (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ i,0<μ i)
    (A : Finset (Fin (n+1))) (j : Insertion n) :
    (determinantMoment (physicalMoment a z μ A j)).re=
      ∑ l : Fin (n+1) → Fin W,(∏ i, (((W-1).factorial:ℝ)/((l i).val.factorial:ℝ))*
        (3*W*‖z‖^2:ℝ)^(l i).val*((W-(l i).val).factorial:ℝ))*
          uncut W A j (z,μ,fun i ↦ (l i).val) := by
  rw [diagonal_expansion hn a z hμ,Complex.re_sum,
    ← sum_forced_factorials a (3*W*‖z‖^2) (fun l ↦ uncut W A j (z,μ,l))]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [spread_mean a z μ A j hs,spread_moment a z hμ A j hs,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

theorem exactCounts (k : ℕ) (hn : 0<n) (A : Finset (Fin (n+1))) :
    ExactCounts k n A := by
  intro j z y
  have he : observable k A j z y=
      (determinantMoment (physicalMoment (0:Fin (k+1)) z (profileMass y) A j)).re := by
    cases j with
    | none => rw [physicalMoment_spectral]; rfl
    | some i => rw [physicalMoment_marked]; rfl
  rw [he]
  exact forced_moment hn (0:Fin (k+1)) z (profileMass_pos y) A j

theorem openExpansions : OpenExpansions :=
  fun k _ _ hn A ↦ exactCounts k hn A

theorem openComparison_of_tableTails (htails : OpenTableTails) :
    OpenActiveColumnComparison :=
  comparison_of_tails openExpansions htails

end NHBandPoisson.RevisedOpen
