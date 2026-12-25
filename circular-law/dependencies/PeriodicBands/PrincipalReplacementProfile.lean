module

public import PeriodicBands.OriginalArrayPrincipalReplacement

/-! # Variance-profile hypotheses supply the literal replacement weights and energy budget -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem original_profile_amplitude_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (t : ι → ι → ℝ) :
    originalAmplitudeMatrix (fun i j => Real.sqrt (S i j)) t = varianceProfileMatrix S 0 (Function.uncurry t) := by
  ext i j
  simp only [originalAmplitudeMatrix, varianceProfileMatrix, Matrix.zero_apply, add_zero, Function.uncurry_apply_pair]

theorem principal_replacement_profile_weight_bounds {m w : ℕ}
    (S : Matrix (Fin m ⊕ Fin w) (Fin m ⊕ Fin w) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U)
    (hInside : ∀ i j : Fin w, (w : ℝ) * S (Sum.inr i) (Sum.inr j) ∈ Set.Icc (ell ^ 2) (U ^ 2)) :
    ∀ i j, principalReplacementWeights (fun i j => Real.sqrt (S i j)) i j ∈ Set.Icc ell U := by
  intro i j
  have hW : 0 ≤ Real.sqrt (w : ℝ) := Real.sqrt_nonneg _
  have hVal : 0 ≤ Real.sqrt (S (Sum.inr i) (Sum.inr j)) := Real.sqrt_nonneg _
  have hSqW := Real.sq_sqrt (Nat.cast_nonneg w : (0 : ℝ) ≤ w)
  have hSqVal := Real.sq_sqrt (hS (Sum.inr i) (Sum.inr j))
  have hSq : (Real.sqrt (w : ℝ) * Real.sqrt (S (Sum.inr i) (Sum.inr j))) ^ 2 =
      (w : ℝ) * S (Sum.inr i) (Sum.inr j) := by rw [mul_pow, hSqW, hSqVal]
  have hRange := hInside i j
  change ell ≤ Real.sqrt (w : ℝ) * Real.sqrt (S (Sum.inr i) (Sum.inr j)) ∧
    Real.sqrt (w : ℝ) * Real.sqrt (S (Sum.inr i) (Sum.inr j)) ≤ U
  constructor <;> nlinarith [mul_nonneg hW hVal, hRange.1, hRange.2]

theorem principal_profile_amplitude_energy_budget {m w : ℕ}
    (S : Matrix (Fin m ⊕ Fin w) (Fin m ⊕ Fin w) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (V : ℝ) (hRows : ∀ i, ∑ j, S i j ≤ V) :
    (∑ i, ∑ j, (Real.sqrt (S i j)) ^ 2) ≤ V * (w + m : ℕ) := by
  simp_rw [Real.sq_sqrt (hS _ _)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hRows i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul] at h
  simpa only [Nat.cast_add, add_comm, mul_comm] using h

end PeriodicBands
