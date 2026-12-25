module

public import NHBandPoisson.CrossoverSourceConjugatedAverages

/-! Mean-square approximation of the increment fields preserves the
weighted quadratic readout on every subarc. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

private theorem sum_mul_le_sqrt_source_sum_sq (S : Finset J) (a b : J → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) :
    (∑ i ∈ S, a i * b i) ≤ Real.sqrt (∑ i ∈ S, (a i)^2) * Real.sqrt (∑ i ∈ S, (b i)^2) := by
  apply (sq_le_sq₀ (Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (hb i hi))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_mul_sq_le_sq_mul_sq S a b

theorem norm_crossoverSource_subarcProducts_sub_le
    (S : Finset J) (H G X Y X' Y' : J → M) {B : ℝ}
    (hB : 0 ≤ B) (hH : ∀ i ∈ S, ‖H i‖ ≤ B) (hG : ∀ i ∈ S, ‖G i‖ ≤ B) :
    ‖(∑ i ∈ S, H i * (X i * Y i) * G i) - (∑ i ∈ S, H i * (X' i * Y' i) * G i)‖ ≤
      B^2 * (Real.sqrt (∑ i ∈ S, ‖X i - X' i‖^2) * Real.sqrt (∑ i ∈ S, ‖Y i‖^2) +
        Real.sqrt (∑ i ∈ S, ‖X' i‖^2) * Real.sqrt (∑ i ∈ S, ‖Y i - Y' i‖^2)) := by
  have hLocal (i : J) (hi : i ∈ S) :
      ‖H i * (X i * Y i) * G i - H i * (X' i * Y' i) * G i‖ ≤
        B^2 * (‖X i - X' i‖ * ‖Y i‖ + ‖X' i‖ * ‖Y i - Y' i‖) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub,
      show X i * Y i - X' i * Y' i = (X i - X' i) * Y i + X' i * (Y i - Y' i) by noncomm_ring]
    let A := (X i - X' i) * Y i + X' i * (Y i - Y' i)
    change ‖H i * A * G i‖ ≤ _
    have hA : ‖A‖ ≤ ‖X i - X' i‖ * ‖Y i‖ + ‖X' i‖ * ‖Y i - Y' i‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    calc
      _ ≤ ‖H i‖ * ‖A‖ * ‖G i‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ B * (‖X i - X' i‖ * ‖Y i‖ + ‖X' i‖ * ‖Y i - Y' i‖) * B := by
        have hHi := hH i hi
        have hGi := hG i hi
        gcongr
      _ = _ := by ring
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hLocal).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (add_le_add
      (sum_mul_le_sqrt_source_sum_sq S _ _ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _))
      (sum_mul_le_sqrt_source_sum_sq S _ _ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)))
    (sq_nonneg _)

end NHBandPoisson
