module

public import NHBandPoisson.CrossoverSourceTraceZeroCross

/-! Freezing conjugations on the cells of a deterministic partition
preserves centered quadratic averages. The bound is pointwise in the
array and applies when the conjugators depend on it. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ} {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 2500000 in
theorem norm_crossoverSource_sum_conjugated_sub_scalar_le
    (cell : J → K) (H X : J → M) (G : K → M) (c : J → ℂ)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hH : ∀ i, IsUnit (H i) ∧ ‖H i‖ ≤ B ∧ ‖(H i)⁻¹‖ ≤ B)
    (hG : ∀ t, IsUnit (G t) ∧ ‖G t‖ ≤ B ∧ ‖(G t)⁻¹‖ ≤ B)
    (hClose : ∀ i, ‖H i - G (cell i)‖ ≤ η) :
    ‖(∑ i, H i * X i * (H i)⁻¹) - (∑ i, c i) • (1 : M)‖ ≤
      (B + B^3) * η * (∑ i, ‖X i - c i • (1 : M)‖) +
      B^2 * ∑ t, ‖∑ i ∈ Finset.univ.filter (fun i ↦ cell i = t), (X i - c i • (1 : M))‖ := by
  let Z (i : J) := X i - c i • (1 : M)
  let A (i : J) := H i * Z i * (H i)⁻¹
  let D (i : J) := G (cell i) * Z i * (G (cell i))⁻¹
  have hScalar (i : J) : H i * (c i • (1 : M)) * (H i)⁻¹ = c i • (1 : M) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hH i).1)]
  have hCenter : (∑ i, H i * X i * (H i)⁻¹) - (∑ i, c i) • (1 : M) = ∑ i, A i := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [A, Z, Matrix.mul_sub, Matrix.sub_mul, hScalar]
  have hInv (i : J) : ‖(H i)⁻¹ - (G (cell i))⁻¹‖ ≤ B^2 * η := by
    rw [Matrix.inv_sub_inv (iff_of_true (hH i).1 (hG (cell i)).1)]
    calc
      _ ≤ ‖(H i)⁻¹‖ * ‖G (cell i) - H i‖ * ‖(G (cell i))⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ B * η * B := by
        rw [norm_sub_rev]
        gcongr
        · exact (hH i).2.2
        · exact hClose i
        · exact (hG (cell i)).2.2
      _ = _ := by ring
  have hDiff (i : J) : ‖A i - D i‖ ≤ (B + B^3) * η * ‖Z i‖ := by
    rw [show A i - D i =
        (H i - G (cell i)) * Z i * (H i)⁻¹ +
        G (cell i) * Z i * ((H i)⁻¹ - (G (cell i))⁻¹) by unfold A D; noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    have h₁ : ‖(H i - G (cell i)) * Z i * (H i)⁻¹‖ ≤ η * ‖Z i‖ * B := by
      calc
        _ ≤ ‖H i - G (cell i)‖ * ‖Z i‖ * ‖(H i)⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ _ := by
          gcongr
          exact hClose i
          exact (hH i).2.2
    have h₂ : ‖G (cell i) * Z i * ((H i)⁻¹ - (G (cell i))⁻¹)‖ ≤ B * ‖Z i‖ * (B^2 * η) := by
      calc
        _ ≤ ‖G (cell i)‖ * ‖Z i‖ * ‖(H i)⁻¹ - (G (cell i))⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ _ := by
          gcongr
          exact (hG (cell i)).2.1
          exact hInv i
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  let Zcell (t : K) := ∑ i ∈ Finset.univ.filter (fun i ↦ cell i = t), Z i
  have hGrouping : (∑ i, D i) = ∑ t, G t * Zcell t * (G t)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cell) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _) D]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Zcell, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    simp only [D, h]
  have hBlock : ‖∑ i, D i‖ ≤ B^2 * ∑ t, ‖Zcell t‖ := by
    rw [hGrouping, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    calc
      _ ≤ ‖G t‖ * ‖Zcell t‖ * ‖(G t)⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ B * ‖Zcell t‖ * B := by
        gcongr
        exact (hG t).2.1
        exact (hG t).2.2
      _ = _ := by ring
  have hErr : ‖∑ i, (A i - D i)‖ ≤ (B + B^3) * η * ∑ i, ‖Z i‖ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hDiff i)
  rw [hCenter, show (∑ i, A i) = (∑ i, (A i - D i)) + ∑ i, D i by
      rw [Finset.sum_sub_distrib, sub_add_cancel]]
  exact (norm_add_le _ _).trans (add_le_add hErr hBlock)

end NHBandPoisson
