module

public import PeriodicBands.ScalarRowFullExteriorEnergy
public import PeriodicBands.ScalarWordPrefix
public import PeriodicBands.MatrixMaximumColumnEnergy

/-! # Literal chronological cleared scalar products and their full exterior energy bounds -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 3000000

def scalarClearedWordPrefix {w : ℕ} (a : ℕ → Fin (2 * w + 1) → ℂ) (z : ℂ) (r : ℕ) :
    ℕ → Matrix (Set.powersetCard (Fin (2 * w)) r) (Set.powersetCard (Fin (2 * w)) r) ℂ
  | 0 => 1
  | n + 1 => (a n ⟨2 * w, by omega⟩ • compound r (scalarRecurrenceTransfer (a n) z)) * scalarClearedWordPrefix a z r n

theorem scalar_cleared_word_factorization {w : ℕ} (a : ℕ → Fin (2 * w + 1) → ℂ) (z : ℂ) (r n : ℕ) :
    scalarClearedWordPrefix a z r n =
      (∏ t ∈ Finset.range n, a t ⟨2 * w, by omega⟩) • compound r (scalarWordPrefix a z n) := by
  induction n with
  | zero => simp only [scalarClearedWordPrefix, scalarWordPrefix, Finset.range_zero, Finset.prod_empty,
      one_smul, compound_identity_matrix]
  | succ n ih =>
    rw [scalarClearedWordPrefix, ih, scalarWordPrefix, compound_mul, Finset.prod_range_succ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem scalar_cleared_word_full_energy_bounds {w : ℕ} (hw : 0 < w)
    (a : ℕ → Fin (2 * w + 1) → ℂ) (z : ℂ) (r n : ℕ) :
    (∀ t < n, a t ⟨2 * w, by omega⟩ ≠ 0) →
    ∀ x : EuclideanSpace ℂ (Set.powersetCard (Fin (2 * w)) r),
      (∏ t ∈ Finset.range n, ‖a t ⟨0, by omega⟩‖ ^ 2 * ‖a t ⟨2 * w, by omega⟩‖ ^ 2 / scalarRowEnergy (a t) z) * ‖x‖ ^ 2 ≤
        ‖(scalarClearedWordPrefix a z r n).toEuclideanLin x‖ ^ 2 ∧
      ‖(scalarClearedWordPrefix a z r n).toEuclideanLin x‖ ^ 2 ≤
        (∏ t ∈ Finset.range n, scalarRowEnergy (a t) z) * ‖x‖ ^ 2 := by
  induction n with
  | zero =>
    intro hβ x
    simp only [scalarClearedWordPrefix, to_euclidean_lin_one, LinearMap.id_apply, Finset.range_zero,
      Finset.prod_empty, one_mul, le_refl, and_self]
  | succ n ih =>
    intro hβ x
    have hPast := ih (fun t ht => hβ t (by omega)) x
    have hRow := scalar_row_full_exterior_energy_bounds hw (a n) z (hβ n (by omega))
      ((scalarClearedWordPrefix a z r n).toEuclideanLin x)
    have hS := (scalar_row_energy_pos_of_endpoint (a n) z (hβ n (by omega))).le
    have hq : 0 ≤ ‖a n ⟨0, by omega⟩‖ ^ 2 * ‖a n ⟨2 * w, by omega⟩‖ ^ 2 / scalarRowEnergy (a n) z := by positivity
    rw [scalarClearedWordPrefix, to_euclidean_lin_mul, LinearMap.comp_apply, Finset.prod_range_succ, Finset.prod_range_succ]
    constructor
    · calc
        _ = (‖a n ⟨0, by omega⟩‖ ^ 2 * ‖a n ⟨2 * w, by omega⟩‖ ^ 2 / scalarRowEnergy (a n) z) *
            ((∏ t ∈ Finset.range n, ‖a t ⟨0, by omega⟩‖ ^ 2 * ‖a t ⟨2 * w, by omega⟩‖ ^ 2 / scalarRowEnergy (a t) z) * ‖x‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hPast.1 hq
        _ ≤ _ := hRow.1
    · calc
        _ ≤ _ := hRow.2
        _ ≤ scalarRowEnergy (a n) z * ((∏ t ∈ Finset.range n, scalarRowEnergy (a t) z) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hPast.2 hS
        _ = _ := by ring

theorem finite_matrix_frobenius_energy_bounds {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℂ) {l u : ℝ}
    (hEnergy : ∀ x : EuclideanSpace ℂ κ, l * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 ∧
      ‖A.toEuclideanLin x‖ ^ 2 ≤ u * ‖x‖ ^ 2) :
    (Fintype.card κ : ℝ) * l ≤ EllipticLaw.matrixFrobeniusSq A ∧
      EllipticLaw.matrixFrobeniusSq A ≤ (Fintype.card κ : ℝ) * u := by
  rw [matrix_frobenius_sq_column_sum]
  have hCol (i : κ) : l ≤ ‖A.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 ∧
      ‖A.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 ≤ u := by
    simpa using hEnergy (EuclideanSpace.single i 1)
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hCol i).1)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hCol i).2)

theorem scalar_cleared_word_frobenius_energy_bounds {w : ℕ} (hw : 0 < w)
    (a : ℕ → Fin (2 * w + 1) → ℂ) (z : ℂ) (r n : ℕ)
    (hβ : ∀ t < n, a t ⟨2 * w, by omega⟩ ≠ 0) :
    (Fintype.card (Set.powersetCard (Fin (2 * w)) r) : ℝ) *
      (∏ t ∈ Finset.range n, ‖a t ⟨0, by omega⟩‖ ^ 2 * ‖a t ⟨2 * w, by omega⟩‖ ^ 2 / scalarRowEnergy (a t) z) ≤
        EllipticLaw.matrixFrobeniusSq (scalarClearedWordPrefix a z r n) ∧
      EllipticLaw.matrixFrobeniusSq (scalarClearedWordPrefix a z r n) ≤
        (Fintype.card (Set.powersetCard (Fin (2 * w)) r) : ℝ) *
          (∏ t ∈ Finset.range n, scalarRowEnergy (a t) z) :=
  finite_matrix_frobenius_energy_bounds _ (scalar_cleared_word_full_energy_bounds hw a z r n hβ)

end PeriodicBands
