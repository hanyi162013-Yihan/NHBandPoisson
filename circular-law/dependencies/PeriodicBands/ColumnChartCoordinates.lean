module

public import PeriodicBands.CoisometryColumnInverse

/-! # Exact selected-coordinate identities in the Cramer column chart -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem maximalColumnChart_selected_columns {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k) (hDet : (P.submatrix id c).det ≠ 0) :
    (maximalColumnChart P c).submatrix id c = 1 := by
  change (P.submatrix id c)⁻¹ * P.submatrix id c = 1
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet)

theorem maximalColumnChart_selected_entry {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k) (hDet : (P.submatrix id c).det ≠ 0)
    (i j : Fin r) : maximalColumnChart P c i (c j) = if i = j then 1 else 0 := by
  have h := congr_fun₂ (maximalColumnChart_selected_columns P c hDet) i j
  simpa only [Matrix.submatrix_apply, Matrix.one_apply, id_eq] using h

theorem maximalColumnChart_split_coordinates {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k) (hc : Function.Injective c)
    (hDet : (P.submatrix id c).det ≠ 0) (w : Fin k → ℂ) (i : Fin r) :
    (maximalColumnChart P c *ᵥ w) i = w (c i) +
      ∑ j : {j // j ∉ Set.range c}, maximalColumnChart P c i j * w j := by
  classical
  let e : Fin r ≃ Set.range c := Equiv.ofInjective c hc
  have hSelected : (∑ j : Set.range c, maximalColumnChart P c i j * w j) = w (c i) := by
    rw [← Equiv.sum_comp e]
    simp only [e, Equiv.ofInjective_apply, maximalColumnChart_selected_entry P c hDet,
      ite_mul, one_mul, zero_mul]
    simp
  have hSplit := Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ Set.range c)
    (fun j => maximalColumnChart P c i j * w j)
  have hFI : Subtype.fintype (fun j : Fin k => j ∈ Set.range c) = (inferInstance : Fintype (Set.range c)) :=
    Subsingleton.elim _ _
  rw [hFI] at hSplit
  change (∑ j, maximalColumnChart P c i j * w j) = _
  rw [← hSplit, hSelected]

theorem maximalColumnChart_affine_coordinate {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k) (hc : Function.Injective c)
    (hDet : (P.submatrix id c).det ≠ 0) (w : Fin k → ℂ) (v : Fin r → ℂ) (i : Fin r) :
    ((P.submatrix id c)⁻¹ *ᵥ (P *ᵥ w + v)) i = w (c i) +
      (∑ j : {j // j ∉ Set.range c}, maximalColumnChart P c i j * w j) +
        ((P.submatrix id c)⁻¹ *ᵥ v) i := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
  change (maximalColumnChart P c *ᵥ w) i + ((P.submatrix id c)⁻¹ *ᵥ v) i = _
  rw [maximalColumnChart_split_coordinates P c hc hDet]

end PeriodicBands
