module

public import NHBandPoisson.GinibreFrameRowMeanShift

/-! Entry bounds for the triangular inverse used in the row-shift
induction depend polynomially on entries and inverse diagonal size. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

private theorem norm_det_le_card_perm (A : M) {B : ℝ}
    (hA : ∀ i j, ‖A i j‖≤B) :
    ‖A.det‖≤(Fintype.card I).factorial*B^Fintype.card I := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm I, B^Fintype.card I := by
      apply Finset.sum_le_sum
      intro p _
      have h : ‖∏ j, A (p j) j‖≤B^Fintype.card I := by
        rw [norm_prod,← Finset.card_univ (α:=I),← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hA _ _)
      rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hp | hp
      · simpa only [hp,one_smul] using h
      · simpa [hp,Units.smul_def] using h
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]

theorem norm_matrix_adjugate_apply_le (A : M) {B : ℝ} (hB : 1≤B)
    (hA : ∀ i j, ‖A i j‖≤B) (i j : I) :
    ‖A.adjugate i j‖≤(Fintype.card I).factorial*B^Fintype.card I := by
  rw [Matrix.adjugate_apply]
  apply norm_det_le_card_perm
  intro l m
  by_cases hl : l=j
  · subst l
    rw [Matrix.updateRow_self]
    by_cases hm : m=i
    · subst m
      simpa only [Pi.single_eq_same,norm_one] using hB
    · rw [Pi.single_eq_of_ne hm,norm_zero]
      exact zero_le_one.trans hB
  · rw [Matrix.updateRow_ne hl]
    exact hA _ _

theorem norm_lowerTriangular_inv_apply_le [LinearOrder I] (A : M) (hTri : A.IsLowerTriangular)
    {B d : ℝ} (hB : 1≤B) (hd : 0<d) (hA : ∀ i j, ‖A i j‖≤B)
    (hDiag : ∀ i, d≤‖A i i‖) (i j : I) :
    ‖A⁻¹ i j‖≤((Fintype.card I).factorial*B^Fintype.card I)/(d^Fintype.card I) := by
  have hD : d^Fintype.card I≤‖A.det‖ := by
    rw [Matrix.det_of_isLowerTriangular _ hTri,norm_prod,← Finset.card_univ (α:=I),← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hd.le) (fun l _ ↦ hDiag l)
  have hDet : IsUnit A.det := isUnit_iff_ne_zero.mpr ((norm_pos_iff.mp ((pow_pos hd _).trans_le hD)))
  rw [Matrix.nonsing_inv_apply _ hDet,Matrix.smul_apply,norm_smul]
  have hInv : ‖(↑hDet.unit⁻¹ : ℂ)‖=‖A.det‖⁻¹ := by
    rw [Units.val_inv_eq_inv_val,norm_inv]
    rfl
  rw [hInv,div_eq_inv_mul]
  exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hd _) hD)
    (norm_matrix_adjugate_apply_le _ hB hA i j) (norm_nonneg _) (by positivity)

theorem norm_matrix_inv_sub_one_apply_le (A : M) (hDet : IsUnit A.det) {B D : ℝ}
    (hB : ∀ i j, ‖A⁻¹ i j‖≤B) (hD : ∀ i j, ‖(A-1) i j‖≤D) (i j : I) :
    ‖(A⁻¹-1) i j‖≤(Fintype.card I:ℝ)*D*B := by
  have he : A⁻¹-1 = (1-A)*A⁻¹ := by rw [sub_mul,one_mul,A.mul_nonsing_inv hDet]
  rw [he,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, D*B := by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul]
      have h : ‖(1-A) i l‖≤D := by
        have h' : 1-A=-(A-1) := (neg_sub A 1).symm
        rw [h',Matrix.neg_apply,norm_neg]
        exact hD i l
      exact mul_le_mul h (hB l j) (norm_nonneg _) ((norm_nonneg _).trans h)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

end NHBandPoisson
