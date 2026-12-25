module

public import NHBandPoisson.HermitianConeMeasure

/-! Trace bounds for the Hermitian coordinates and the determinant of a positive shift. -/

@[expose] public noncomputable section

open Matrix Unitary
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

theorem norm_apply_le_trace_re_of_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.PosDef) (i j : Fin k) : ‖A i j‖ ≤ A.trace.re := by
  obtain ⟨B,hB,hBsq⟩ := exists_posDef_squareRoot hA
  have hGram : A = B*Bᴴ := by rw [hB.isHermitian,hBsq]
  have hEntry (i j : Fin k) : A i j = ∑ a, B i a * star (B j a) := by
    rw [hGram,Matrix.mul_apply]
    rfl
  have hDiag (i : Fin k) : (A i i).re = ∑ a, ‖B i a‖^2 := by
    rw [hEntry,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (B i a * (starRingEnd ℂ) (B i a)).re = _
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hTrace : A.trace.re = ∑ p, ∑ a, ‖B p a‖^2 := by
    unfold Matrix.trace
    simp only [Complex.re_sum,Matrix.diag_apply,hDiag]
  have hMax (p : Fin k) : (∑ a, ‖B p a‖^2) ≤ A.trace.re := by
    rw [hTrace]
    exact Finset.single_le_sum (f := fun i : Fin k ↦ ∑ j : Fin k, ‖B i j‖^2)
      (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ sq_nonneg ‖B i j‖)) (Finset.mem_univ p)
  calc
    ‖A i j‖ = ‖∑ a, B i a * star (B j a)‖ := by rw [hEntry]
    _ ≤ ∑ a, ‖B i a * star (B j a)‖ := norm_sum_le _ _
    _ ≤ ∑ a, (‖B i a‖^2+‖B j a‖^2)/2 := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul,norm_star]
      nlinarith [sq_nonneg (‖B i a‖-‖B j a‖)]
    _ ≤ A.trace.re := by
      rw [← Finset.sum_div,Finset.sum_add_distrib]
      linarith [hMax i,hMax j]

theorem norm_hermitianMatrixCoordinates_le_trace {k : ℕ} (x : HermitianMatrixCoordinates k)
    (hA : (hermitianMatrixOfCoordinates x).PosDef) :
    ‖x‖ ≤ (hermitianMatrixOfCoordinates x).trace.re := by
  let A := hermitianMatrixOfCoordinates x
  have hTr : 0 ≤ A.trace.re := by
    unfold Matrix.trace
    rw [Complex.re_sum]
    exact Finset.sum_nonneg (fun i _ ↦ (Complex.pos_iff.mp (hA.diag_pos (i := i))).1.le)
  rw [Prod.norm_def,max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg hTr).mpr ?_,(pi_norm_le_iff_of_nonneg hTr).mpr ?_⟩
  · intro i
    simpa only [A,hermitianMatrixOfCoordinates_diag,Complex.norm_real] using norm_apply_le_trace_re_of_posDef hA i i
  · intro a
    simpa only [A,hermitianMatrixOfCoordinates_above x a.2.property] using
      norm_apply_le_trace_re_of_posDef hA a.1 a.2.val

private theorem one_add_sum_le_prod_nonneg {I : Type*} (s : Finset I) (x : I → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 + (∑ i ∈ s, x i) ≤ ∏ i ∈ s, (1+x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have h1 := hx i (Finset.mem_insert_self _ _)
    have h2 := fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    have h3 := mul_le_mul_of_nonneg_left (ih h2) (by positivity : 0 ≤ 1+x i)
    have h4 := mul_nonneg h1 (Finset.sum_nonneg h2)
    nlinarith

theorem det_re_one_add_two_smul_eq_eigenvalue_prod {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.PosDef) :
    (1 + (2:ℂ) • A).det.re = ∏ j, (1+2*hA.isHermitian.eigenvalues j) := by
  let U := hA.isHermitian.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ _ U
  let d := hA.isHermitian.eigenvalues
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun j ↦ (d j : ℂ))
  let E : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun j ↦ ((1+2*d j:ℝ) : ℂ))
  have hA' : A = F D := hA.isHermitian.spectral_theorem
  have hE : E = 1 + (2:ℂ) • D := by
    ext i j
    by_cases h : i = j
    · subst j; simp [D,E,smul_eq_mul]
    · simp [D,E,h]
  have hEq : 1 + (2:ℂ) • A = F E := by
    rw [hA',hE,map_add,map_one,map_smul]
  have hUnit : (↑U : Matrix (Fin k) (Fin k) ℂ).det * (↑(star U) : Matrix (Fin k) (Fin k) ℂ).det = 1 := by
    rw [← Matrix.det_mul,Unitary.coe_mul_star_self,Matrix.det_one]
  have hDet : (F E).det = E.det := by
    unfold F
    rw [Unitary.conjStarAlgAut_apply,Matrix.det_mul,Matrix.det_mul,← Unitary.coe_star,mul_right_comm,hUnit,one_mul]
  rw [hEq,hDet]
  unfold E
  rw [Matrix.det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]

theorem det_re_le_det_re_one_add_two_smul {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.PosDef) : A.det.re ≤ (1 + (2:ℂ) • A).det.re := by
  let d := hA.isHermitian.eigenvalues
  have h : A.det.re = ∏ j, d j := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    change (∏ j, (d j : ℂ)).re = _
    rw [← Complex.ofReal_prod,Complex.ofReal_re]
  rw [h,det_re_one_add_two_smul_eq_eigenvalue_prod hA]
  apply Finset.prod_le_prod₀
  · exact fun j _ ↦ (hA.eigenvalues_pos j).le
  · intro j _
    change d j ≤ 1+2*d j
    linarith [show 0 < d j from hA.eigenvalues_pos j]

theorem one_add_trace_le_det_re_one_add_two_smul {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.PosDef) : 1+A.trace.re ≤ (1 + (2:ℂ) • A).det.re := by
  let d := hA.isHermitian.eigenvalues
  have hTr : A.trace.re = ∑ j, d j := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    change (∑ j, (d j : ℂ)).re = _
    rw [← Complex.ofReal_sum,Complex.ofReal_re]
  rw [hTr,det_re_one_add_two_smul_eq_eigenvalue_prod hA]
  have h := one_add_sum_le_prod_nonneg Finset.univ (fun j ↦ 2*d j)
    (fun j _ ↦ mul_nonneg (by norm_num) (hA.eigenvalues_pos j).le)
  rw [← Finset.mul_sum] at h
  have hp : 0 ≤ ∑ j, d j := Finset.sum_nonneg (fun j _ ↦ (hA.eigenvalues_pos j).le)
  linarith

end NHBandPoisson
