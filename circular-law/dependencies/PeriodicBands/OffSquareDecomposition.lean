module

public import PeriodicBands.FreshKernelDeformation

/-! # The exact split into tested columns and outside columns -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def testedColumnSupport {w m : ℕ} (c : Fin m ↪o Fin w) : Finset (Fin w) := Finset.univ.image c

def offSquareColumns {r w m : ℕ} (Z : Matrix (Fin r) (Fin w) ℂ) (c : Fin m ↪o Fin w) : Matrix (Fin r) (Fin w) ℂ :=
  fun i j => if j ∈ testedColumnSupport c then 0 else Z i j

theorem offSquareColumns_tested_zero {r w m : ℕ} (Z : Matrix (Fin r) (Fin w) ℂ) (c : Fin m ↪o Fin w)
    (i : Fin r) (j : Fin m) : offSquareColumns Z c i (c j) = 0 := by
  simp [offSquareColumns, testedColumnSupport]

theorem testedColumnSupport_card {w m : ℕ} (c : Fin m ↪o Fin w) : (testedColumnSupport c).card = m := by
  simp [testedColumnSupport, Finset.card_image_of_injective _ c.injective]

theorem tested_column_product_sum {r w m s : ℕ} (Z : Matrix (Fin r) (Fin w) ℂ)
    (Q : Matrix (Fin w) (Fin s) ℂ) (c : Fin m ↪o Fin w) (i : Fin r) (j : Fin s) :
    ((Z.submatrix id c) * (Q.submatrix c id)) i j = ∑ k ∈ testedColumnSupport c, Z i k * Q k j := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, testedColumnSupport]
  rw [Finset.sum_image (by intro a _ b _ hab; exact c.injective hab)]

theorem matrix_product_tested_column_split {r w m s : ℕ} (Z : Matrix (Fin r) (Fin w) ℂ)
    (Q : Matrix (Fin w) (Fin s) ℂ) (c : Fin m ↪o Fin w) :
    Z * Q = offSquareColumns Z c * Q + (Z.submatrix id c) * (Q.submatrix c id) := by
  ext i j
  change (∑ k, Z i k * Q k j) = (∑ k, offSquareColumns Z c i k * Q k j) +
    ((Z.submatrix id c) * (Q.submatrix c id)) i j
  rw [tested_column_product_sum]
  have hTerm (k : Fin w) : Z i k * Q k j = offSquareColumns Z c i k * Q k j +
      (if k ∈ testedColumnSupport c then Z i k * Q k j else 0) := by
    by_cases hk : k ∈ testedColumnSupport c <;> simp [offSquareColumns, hk]
  calc
    _ = ∑ k : Fin w, (offSquareColumns Z c i k * Q k j +
        if k ∈ testedColumnSupport c then Z i k * Q k j else 0) := Finset.sum_congr rfl (fun k _ => hTerm k)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem deformed_product_tested_column_split {r w m s : ℕ}
    (Z D : Matrix (Fin r) (Fin w) ℂ) (Q : Matrix (Fin w) (Fin s) ℂ) (c : Fin m ↪o Fin w) :
    (Z + D) * Q = (offSquareColumns Z c + D) * Q + (Z.submatrix id c) * (Q.submatrix c id) := by
  rw [Matrix.add_mul, Matrix.add_mul, matrix_product_tested_column_split Z Q c]
  abel

end PeriodicBands
