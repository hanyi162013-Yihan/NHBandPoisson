module

public import NHBandPoisson.GinibreRadialAngularChart

/-! Trace identities and norm estimates for the angular factor at one site. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "HS" => ginibreHilbertSchmidtSq

theorem ginibreHilbertSchmidtSq_eq_sum (A : M) :
    HS A = ∑ i : F, ∑ j : F, ‖A i j‖^2 :=
  trace_re_conjTranspose_mul_eq_sum_directionLengthSq A

theorem ginibreHilbertSchmidtSq_nonneg' (A : M) : 0 ≤ HS A := by
  rw [ginibreHilbertSchmidtSq_eq_sum]
  positivity

theorem sq_norm_le_ginibreHilbertSchmidtSq (A : M) : ‖A‖^2 ≤ HS A := by
  have h : 0 ≤ HS A := ginibreHilbertSchmidtSq_nonneg' A
  have hEntry (i j : F) : ‖A i j‖^2 ≤ HS A := by
    rw [ginibreHilbertSchmidtSq_eq_sum]
    exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖A i j‖) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ sq_nonneg ‖A i j‖)) (Finset.mem_univ i))
  have hP : ‖A‖ ≤ Real.sqrt (HS A) :=
    (Matrix.norm_le_iff (Real.sqrt_nonneg _)).mpr (fun i j ↦ by
      exact (Real.le_sqrt (norm_nonneg _) h).mpr (hEntry i j))
  exact (pow_le_pow_left₀ (norm_nonneg _) hP 2).trans_eq (Real.sq_sqrt h)

theorem ginibreHilbertSchmidtSq_le_sq_norm (A : M) :
    HS A ≤ (k:ℝ)^2*‖A‖^2 := by
  rw [ginibreHilbertSchmidtSq_eq_sum]
  calc
    _ ≤ ∑ _i : F, ∑ _j : F, ‖A‖^2 := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_entry_le_entrywise_sup_norm A) _
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem ginibreHilbertSchmidtSq_add_le (A B : M) : HS (A+B) ≤ 2*(HS A+HS B) := by
  simp only [ginibreHilbertSchmidtSq_eq_sum,Finset.mul_sum,← Finset.sum_add_distrib,mul_add,Matrix.add_apply]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A i j) (B i j)) 2
  nlinarith only [h,sq_nonneg (‖A i j‖-‖B i j‖)]

theorem ginibreHilbertSchmidtSq_smul (x : ℂ) (A : M) : HS (x • A) = ‖x‖^2*HS A := by
  simp only [ginibreHilbertSchmidtSq_eq_sum,Matrix.smul_apply,smul_eq_mul,
    norm_mul,mul_pow,Finset.mul_sum]

theorem trace_re_unitary_sub_one_eq_ginibreHilbertSchmidtSq (V : U) :
    (V.val-(1:M)).trace.re = -HS (V.val-1)/2 := by
  unfold ginibreHilbertSchmidtSq
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,
    complexUnitary_conjTranspose_mul,Matrix.mul_one,Matrix.one_mul,Matrix.trace_sub,
    Matrix.trace_conjTranspose,Complex.sub_re,Complex.star_def,Complex.conj_re]
  ring

theorem ginibreHilbertSchmidtSq_add_adjoint_eq (E : M) :
    HS (E+Eᴴ) = 2*(HS E + (E*E).trace.re) := by
  unfold ginibreHilbertSchmidtSq
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,Matrix.add_mul,
    Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  rw [Matrix.trace_mul_comm E Eᴴ,
    show Eᴴ*Eᴴ=(E*E)ᴴ from (Matrix.conjTranspose_mul _ _).symm,
    Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re]
  ring

theorem ginibreUnitary_sub_one_add_adjoint (V : U) :
    (V.val-(1:M))+(V.val-1)ᴴ = -((V.val-1)ᴴ*(V.val-1)) := by
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,
    complexUnitary_conjTranspose_mul,Matrix.mul_one,Matrix.one_mul]
  abel

theorem trace_re_log_det_norm_le (E : M) (h : IsUnit ((1:M)+E).det) :
    Real.log ‖((1:M)+E).det‖ ≤ E.trace.re + HS E/2 := by
  let Γ := (1:M)+E
  have hU : IsUnit (Γᴴ*Γ) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [Matrix.det_mul,Matrix.det_conjTranspose]
    exact h.star.mul h)
  have hP := (Matrix.posSemidef_conjTranspose_mul_self Γ).posDef_iff_isUnit.mpr hU
  have hLog := log_det_re_le_trace_re_sub_card (Γᴴ*Γ) hP
  rw [det_re_conjTranspose_mul_norm_sq,Real.log_pow,Fintype.card_fin] at hLog
  have hTrace : (Γᴴ*Γ).trace.re-(k:ℝ)=2*E.trace.re+HS E := by
    simp only [Γ,ginibreHilbertSchmidtSq,Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,Matrix.trace_add,
      Matrix.trace_one,Fintype.card_fin,Matrix.trace_conjTranspose,Complex.add_re,Complex.star_def,
      Complex.conj_re,Complex.natCast_re]
    ring
  change Real.log ‖Γ.det‖ ≤ _
  norm_num at hLog
  linarith only [hLog,hTrace]

theorem ginibre_nonsing_inv_sub_one_eq_cubic_remainder (E : M) (h : IsUnit ((1:M)+E).det) :
    ((1:M)+E)⁻¹-1 = -E+E^2-((1:M)+E)⁻¹*E^3 := by
  let Γ := (1:M)+E
  have hPoly : Γ*(1-E+E^2) = 1+E^3 := by unfold Γ; noncomm_ring
  have hMul := congrArg (fun X : M ↦ Γ⁻¹*X) hPoly
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one] at hMul
  change Γ⁻¹-1=_
  calc
    _ = (Γ⁻¹+Γ⁻¹*E^3)-1-Γ⁻¹*E^3 := by abel
    _ = _ := by rw [← hMul]; abel

theorem norm_trace_le_card_mul_entrywise_norm (A : M) : ‖A.trace‖ ≤ (k:ℝ)*‖A‖ := by
  rw [Matrix.trace]
  calc
    _ ≤ ∑ i : F, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : F, ‖A‖ := Finset.sum_le_sum fun i _ ↦ Matrix.norm_entry_le_entrywise_sup_norm _
    _ = _ := by simp [nsmul_eq_mul]

end NHBandPoisson
