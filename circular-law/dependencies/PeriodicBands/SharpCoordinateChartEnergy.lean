module

public import PeriodicBands.ColumnChartCoordinates
public import EllipticLaw.Appendix.FrobeniusTrace

/-! # The sharp Hilbert--Schmidt count in the maximum-volume coordinate chart -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem coisometry_chart_frobenius_identity {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (hP : P * P.conjTranspose = 1) (c : Fin r → Fin k) :
    matrixFrobeniusSq (maximalColumnChart P c) = matrixFrobeniusSq (P.submatrix id c)⁻¹ := by
  let A := (P.submatrix id c)⁻¹
  have hMat : maximalColumnChart P c * (maximalColumnChart P c).conjTranspose = A * A.conjTranspose := by
    calc
      _ = A * (P * P.conjTranspose) * A.conjTranspose := by
        simp only [maximalColumnChart, Matrix.conjTranspose_mul, Matrix.mul_assoc, A]
      _ = _ := by rw [hP, Matrix.mul_one]
  rw [frobeniusSq_eq_trace_mul_conjTranspose_re, frobeniusSq_eq_trace_mul_conjTranspose_re, hMat]

theorem maximalColumnChart_selected_square_sum {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k) (hc : Function.Injective c)
    (hDet : (P.submatrix id c).det ≠ 0) (i : Fin r) :
    (∑ j : Set.range c, ‖maximalColumnChart P c i j‖ ^ 2) = 1 := by
  classical
  let e : Fin r ≃ Set.range c := Equiv.ofInjective c hc
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.ofInjective_apply, maximalColumnChart_selected_entry P c hDet,
    apply_ite, norm_one, norm_zero, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  simp

theorem maximalColumnChart_row_square_bound {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k) (hc : Function.Injective c)
    (hDet : (P.submatrix id c).det ≠ 0) (hEntries : ∀ i j, ‖maximalColumnChart P c i j‖ ≤ 1) (i : Fin r) :
    (∑ j, ‖maximalColumnChart P c i j‖ ^ 2) ≤ (k - r : ℕ) + 1 := by
  classical
  have hRange : Fintype.card (Set.range c) = r := by
    exact (Fintype.card_congr (Equiv.ofInjective c hc)).symm.trans (Fintype.card_fin r)
  have hRest : Fintype.card {j : Fin k // j ∉ Set.range c} = k - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hRange]
  have hRestBound : (∑ j : {j : Fin k // j ∉ Set.range c}, ‖maximalColumnChart P c i j‖ ^ 2) ≤ (k - r : ℕ) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun (j : {j : Fin k // j ∉ Set.range c}) _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hEntries i j) 2)
    simpa only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hRest] using! h
  have hSplit := Fintype.sum_subtype_add_sum_subtype (fun j : Fin k => j ∈ Set.range c)
    (fun j => ‖maximalColumnChart P c i j‖ ^ 2)
  have hFI : Subtype.fintype (fun j : Fin k => j ∈ Set.range c) = (inferInstance : Fintype (Set.range c)) :=
    Subsingleton.elim _ _
  rw [hFI, maximalColumnChart_selected_square_sum P c hc hDet i] at hSplit
  linarith

theorem coisometry_maximal_column_inverse_frobenius_bound {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (hP : P * P.conjTranspose = 1)
    (c : Fin r → Fin k) (hc : Function.Injective c) (hDet : (P.submatrix id c).det ≠ 0)
    (hMax : ∀ d : Fin r → Fin k, ‖(P.submatrix id d).det‖ ≤ ‖(P.submatrix id c).det‖) :
    matrixFrobeniusSq (P.submatrix id c)⁻¹ ≤ (r : ℝ) * ((k - r : ℕ) + 1) := by
  rw [← coisometry_chart_frobenius_identity P hP c]
  unfold matrixFrobeniusSq
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    maximalColumnChart_row_square_bound P c hc hDet (maximal_column_chart_entry_bound P c hDet hMax) i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using! h

theorem coisometry_has_sharp_coordinate_inverse {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (hP : P * P.conjTranspose = 1) :
    ∃ c : Fin r → Fin k, Function.Injective c ∧ (P.submatrix id c).det ≠ 0 ∧
      matrixFrobeniusSq (P.submatrix id c)⁻¹ ≤ (r : ℝ) * ((k - r : ℕ) + 1) := by
  obtain ⟨c, hc, hDet, hMax⟩ := coisometry_maximal_column_minor P hP
  exact ⟨c, hc, hDet, coisometry_maximal_column_inverse_frobenius_bound P hP c hc hDet hMax⟩

end PeriodicBands
