module

public import BernoulliLinearAlgebra.GramPositivity

/-! # Positive logarithmic graph volume and its product bound

The product estimate follows by summing the actual compound-matrix
Hilbert--Schmidt inequalities. No singular-value inequality is assumed.
-/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.Frobenius
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

def graphLogVolume (A : Matrix ι ι ℂ) : ℝ := Real.log (BernoulliLinearAlgebra.gramVolume A)

omit [LinearOrder ι] in
theorem graphLogVolume_eq_half_log_gramEnergy (A : Matrix ι ι ℂ) :
    graphLogVolume A = Real.log (gramEnergy A) / 2 := by
  exact Real.log_sqrt (gramEnergy_pos A).le

theorem graphLogVolume_nonneg (A : Matrix ι ι ℂ) : 0 ≤ graphLogVolume A := by
  rw [graphLogVolume_eq_half_log_gramEnergy]
  exact div_nonneg (Real.log_nonneg (one_le_gramEnergy A)) (by norm_num)

theorem exp_graphLogVolume (A : Matrix ι ι ℂ) : Real.exp (graphLogVolume A) = gramVolume A :=
  Real.exp_log (gramVolume_pos A)

theorem compoundEnergyReal_mul_le (A B : Matrix ι ι ℂ) (k : ℕ) :
    compoundEnergyReal k (A * B) ≤ compoundEnergyReal k A * compoundEnergyReal k B := by
  unfold compoundEnergyReal
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (compound_frobenius_norm_mul_le k A B) 2

theorem graphEnergy_mul_le (A B : Matrix ι ι ℂ) :
    gramEnergy (A * B) ≤ gramEnergy A * gramEnergy B := by
  simp only [gramEnergy_eq_sum_compoundEnergyReal]
  calc
    (∑ k ∈ Finset.range (Fintype.card ι + 1), compoundEnergyReal k (A * B)) ≤
        ∑ k ∈ Finset.range (Fintype.card ι + 1), compoundEnergyReal k A * compoundEnergyReal k B :=
      Finset.sum_le_sum (fun k _ => compoundEnergyReal_mul_le A B k)
    _ ≤ ∑ k ∈ Finset.range (Fintype.card ι + 1), compoundEnergyReal k A *
        (∑ j ∈ Finset.range (Fintype.card ι + 1), compoundEnergyReal j B) := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact Finset.single_le_sum (s := Finset.range (Fintype.card ι + 1))
        (f := fun j => compoundEnergyReal j B) (fun j _ => sq_nonneg _) hk
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem graphLogVolume_mul_le (A B : Matrix ι ι ℂ) :
    graphLogVolume (A * B) ≤ graphLogVolume A + graphLogVolume B := by
  have hLog := Real.log_le_log (gramEnergy_pos (A * B)) (graphEnergy_mul_le A B)
  rw [Real.log_mul (gramEnergy_pos A).ne' (gramEnergy_pos B).ne'] at hLog
  simp only [graphLogVolume_eq_half_log_gramEnergy]
  linarith

end PeriodicBands
