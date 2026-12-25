module

public import NHBandPoisson.CrossoverShearRegressionTube
public import NHBandPoisson.GinibreBorderPerturbationNorms
public import NHBandPoisson.GinibreFrameClosingWeightBounds

/-! Bounds on the frozen triangular entry and diagonal paths give
operator bounds for both the closing weights and their inverse mean. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n + 1)
local notation "M" => Matrix I I ℂ

private theorem norm_le_rank_mul_of_entries (A : M) {H : ℝ} (hH : 0 ≤ H)
    (hA : ∀ i j, ‖A i j‖ ≤ H) : ‖A‖ ≤ (k : ℝ) * H := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hH)).mp
  calc
    _ ≤ ginibreComplexFrobeniusSq A := sq_norm_ginibreL2Operator_le_frobenius A
    _ ≤ ∑ _ : I, ∑ _ : I, H ^ 2 := by
      unfold ginibreComplexFrobeniusSq
      exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem ginibreFrameClosingRowWeight_opNorm_bounds
    {T D₀ : ℝ} (hT : 0 ≤ T) (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k)
    (hE : ∀ (i : J) (b c : I), ‖(ginibreFrameClosingRowWeight a x i - 1) b c‖ ≤ T)
    (hD : ∀ (i : J) (b : I), -D₀ ≤ ginibreFrameClosingRowWeightExponent a x i b) :
    let E := ginibreFrameClosingRowWeight a x
    (∀ i, ‖E i‖ ≤ (k : ℝ) * (1 + T)) ∧
      ‖(ginibreFrameMeanWeight E)⁻¹‖ ≤ (k : ℝ) *
        ((k.factorial : ℝ) * (1 + T) ^ k * Real.exp (D₀ * k)) := by
  intro E
  have h₁ : 0 ≤ 1 + T := by linarith
  refine ⟨fun i ↦ norm_le_rank_mul_of_entries (E i) h₁ ?_, ?_⟩
  · intro b c
    have h := norm_add_le ((E i - 1) b c) ((1 : M) b c)
    rw [Matrix.sub_apply, sub_add_cancel] at h
    exact h.trans ((add_le_add (hE i b c) (norm_ginibreFrameOne_entry_le b c)).trans_eq (add_comm _ _))
  · apply norm_le_rank_mul_of_entries _ (by positivity)
    exact norm_ginibreFrameClosingMeanWeight_inverse_le a x hT hE hD

end NHBandPoisson
