module

public import NHBandPoisson.GinibreHadamardBound
public import NHBandPoisson.GinibreBorderedDeterminantBound
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A perturbation supported on a finite collection of rows is
controlled by a product of the individual row costs. The estimate
also applies when the perturbed determinant vanishes. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators ComplexOrder

namespace NHBandPoisson

def crossoverMatrixRow {I J : Type*} (A : Matrix I J ℂ) (i : I) :
    Matrix Unit J ℂ :=
  Matrix.of (fun _ j ↦ A i j)

theorem sq_norm_crossoverMatrixRow {I J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I J ℂ) (i : I) :
    ‖crossoverMatrixRow A i‖^2=∑ j, ‖A i j‖^2 := by
  let R := crossoverMatrixRow A i
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Rᴴ
  rw [Matrix.conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose,← pow_two] at h
  have hR : R*Rᴴ=((∑ j, ‖A i j‖^2:ℝ):ℂ) • (1:Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp only [R,crossoverMatrixRow,Matrix.mul_apply,Matrix.of_apply,Matrix.conjTranspose_apply,
      Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one,Complex.ofReal_sum]
  rw [hR,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))] at h
  exact h.symm

theorem norm_det_le_crossoverRowProduct {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) :
    ‖A.det‖≤∏ i, ‖crossoverMatrixRow A i‖ := by
  let B := A*Aᴴ
  have hB : B.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A
  let e := (Fintype.equivFin I).symm
  have h := re_det_le_prod_re_diagonal_of_posSemidef (B.submatrix e e) (hB.submatrix e)
  rw [Matrix.det_submatrix_equiv_self] at h
  change B.det.re ≤ ∏ i, (B (e i) (e i)).re at h
  rw [Equiv.prod_comp e (fun i ↦ (B i i).re)] at h
  have hDet : B.det.re=‖A.det‖^2 := by
    unfold B
    rw [Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  have hDiag (i : I) : (B i i).re=‖crossoverMatrixRow A i‖^2 := by
    simp only [B,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.re_sum,Complex.ofReal_re,sq_norm_crossoverMatrixRow]
  rw [hDet] at h
  simp_rw [hDiag,Finset.prod_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).mp h

theorem norm_crossoverMatrixRow_le_sum_norm {I J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I J ℂ) (i : I) :
    ‖crossoverMatrixRow A i‖≤∑ j, ‖A i j‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp
  rw [sq_norm_crossoverMatrixRow]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)

set_option maxHeartbeats 3000000 in
theorem norm_det_crossoverDefect_ratio_le_indexed {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (A : Matrix I I ℂ) (hA : IsUnit A.det)
    (U : Matrix I K ℂ) (R : Matrix K I ℂ) :
    ‖(A+U*R).det/A.det‖≤
      ∏ i, (1+‖crossoverMatrixRow R i‖*(‖A⁻¹‖*‖U‖)) := by
  let D := A⁻¹*U
  let B : Matrix K K ℂ := 1+R*D
  have hEq : A+U*R=A*(1+D*R) := by
    unfold D
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc A,← Matrix.mul_assoc A,
      Matrix.mul_nonsing_inv A hA,Matrix.one_mul]
  have hDet : (A+U*R).det/A.det=B.det := by
    rw [hEq,Matrix.det_mul,Matrix.det_one_add_mul_comm,mul_div_cancel_left₀ _ hA.ne_zero]
  rw [hDet]
  refine (norm_det_le_crossoverRowProduct B).trans (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) ?_)
  intro i _
  have hId : crossoverMatrixRow B i=
      crossoverMatrixRow (1:Matrix K K ℂ) i+crossoverMatrixRow R i*D := rfl
  have hOne : ‖crossoverMatrixRow (1:Matrix K K ℂ) i‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [sq_norm_crossoverMatrixRow]
    have h (j : K) : ‖(1:Matrix K K ℂ) i j‖^2=if i=j then 1 else 0 := by
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    simp only [h,Finset.sum_ite_eq,Finset.mem_univ,ite_true,one_pow]
  rw [hId]
  refine (norm_add_le _ _).trans ?_
  rw [hOne]
  apply add_le_add le_rfl
  exact (Matrix.l2_opNorm_mul (crossoverMatrixRow R i) D).trans
    (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul A⁻¹ U) (norm_nonneg _))

theorem norm_det_crossoverDefect_ratio_le {k n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det)
    (U : Matrix (Fin n) (Fin k) ℂ) (R : Matrix (Fin k) (Fin n) ℂ) :
    ‖(A+U*R).det/A.det‖≤
      ∏ i, (1+‖crossoverMatrixRow R i‖*(‖A⁻¹‖*‖U‖)) :=
  norm_det_crossoverDefect_ratio_le_indexed A hA U R

set_option maxHeartbeats 2500000 in
theorem norm_det_crossoverDefect_changedRows_ratio_le {k n : ℕ}
    (A D : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det)
    (e : Fin (k+1) ↪ Fin n)
    (hRows : ∀ i ∉ Set.range e, ∀ j, D i j=A i j) :
    ‖D.det/A.det‖≤∏ j, (1+‖crossoverMatrixRow ((D-A).submatrix e id) j‖*‖A⁻¹‖) := by
  let U := (flagActiveRows e)ᴴ
  let R := (D-A).submatrix e id
  have hU : ‖U‖=1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self U
    change ‖(flagActiveRows e)ᴴᴴ*(flagActiveRows e)ᴴ‖=‖U‖*‖U‖ at h
    rw [Matrix.conjTranspose_conjTranspose,flagActiveRows_mul_adjoint,norm_one,← pow_two] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.symm.trans (by norm_num))
  have hD : D=A+U*R := by
    ext i j
    by_cases hi : i∈Set.range e
    · obtain ⟨b,rfl⟩ := hi
      have he : (U*R) (e b) j=D (e b) j-A (e b) j := by
        simp only [U,R,Matrix.mul_apply,Matrix.conjTranspose_apply,flagActiveRows_apply,
          e.injective.eq_iff,apply_ite,star_one,star_zero,ite_mul,one_mul,zero_mul,
          Finset.sum_ite_eq',Finset.mem_univ,ite_true,Matrix.submatrix_apply,id_eq,Matrix.sub_apply]
      rw [Matrix.add_apply,he,add_sub_cancel]
    · have he : (U*R) i j=0 := by
        simp only [U,Matrix.mul_apply,Matrix.conjTranspose_apply,flagActiveRows_apply]
        have hh (b : Fin (k+1)) : e b≠i := fun h ↦ hi ⟨b,h⟩
        simp [hh]
      rw [hRows i hi j,Matrix.add_apply,he,add_zero]
  conv_lhs => rw [hD]
  have h := norm_det_crossoverDefect_ratio_le A hA U R
  rw [hU,mul_one] at h
  exact h

theorem norm_crossoverMatrixRow_le_operatorNorm {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I J ℂ) (i : I) :
    ‖crossoverMatrixRow A i‖≤‖A‖ := by
  let e : Unit ↪ I := ⟨fun _ ↦ i,fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let E := flagActiveRows e
  have hE : ‖E‖=1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Eᴴ
    rw [Matrix.conjTranspose_conjTranspose,flagActiveRows_mul_adjoint,norm_one,
      Matrix.l2_opNorm_conjTranspose,← pow_two] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.symm.trans (by norm_num))
  have hR : crossoverMatrixRow A i=E*A := by
    change _=flagActiveRows e*A
    rw [flagActiveRows_mul]
    rfl
  rw [hR]
  exact (Matrix.l2_opNorm_mul E A).trans_eq (by rw [hE,one_mul])

theorem norm_det_crossoverDefect_changedRows_ratio_uniform_le {k n : ℕ}
    (A D : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) (e : Fin (k+1) ↪ Fin n)
    (hRows : ∀ i ∉ Set.range e, ∀ j, D i j=A i j) {M K : ℝ}
    (hA₁ : ‖A‖≤M) (hD₁ : ‖D‖≤M) (hA₂ : ‖A⁻¹‖≤K) :
    ‖D.det/A.det‖≤(1+2*M*K)^(k+1) := by
  have hM : 0≤M := (norm_nonneg _).trans hA₁
  have hK : 0≤K := (norm_nonneg _).trans hA₂
  refine (norm_det_crossoverDefect_changedRows_ratio_le A D hA e hRows).trans ?_
  calc
    _ ≤ ∏ _ : Fin (k+1), (1+2*M*K) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      intro j _
      have hr : crossoverMatrixRow ((D-A).submatrix e id) j=
          crossoverMatrixRow (D-A) (e j) := rfl
      rw [hr]
      have hRow := (norm_crossoverMatrixRow_le_operatorNorm (D-A) (e j)).trans
        ((norm_sub_le D A).trans ((add_le_add hD₁ hA₁).trans_eq (by ring : M+M=2*M)))
      exact add_le_add le_rfl (mul_le_mul hRow hA₂ (norm_nonneg _) (by positivity))
    _ = _ := by simp

end NHBandPoisson
