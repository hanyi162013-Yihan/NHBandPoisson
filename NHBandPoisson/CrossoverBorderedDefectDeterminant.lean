module

public import NHBandPoisson.CrossoverDefectDeterminant

/-! A bordered determinant bound relative to an invertible regular
operator. The normal columns are charged by their total squared
norm, and only the changed spatial rows pay individual costs. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators ComplexOrder

namespace NHBandPoisson

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem crossoverMatrixRow_mul {S : Type*}
    (A : Matrix S I ℂ) (B : Matrix I J ℂ) (i : S) :
    crossoverMatrixRow (A*B) i = crossoverMatrixRow A i * B := rfl

private theorem norm_crossoverMatrixRow_one (i : I) :
    ‖crossoverMatrixRow (1 : Matrix I I ℂ) i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq_norm_crossoverMatrixRow]
  have h (j : I) : ‖(1:Matrix I I ℂ) i j‖^2=if i=j then 1 else 0 := by
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  simp only [h,Finset.sum_ite_eq,Finset.mem_univ,ite_true,one_pow]

/-- This estimate allows the bordered matrix and the changed
spatial matrix to be singular. -/
theorem norm_det_crossoverBorderedDefect_ratio_le
    (A D : Matrix I I ℂ) (P : Matrix I J ℂ) (Q : Matrix J I ℂ)
    (hA : IsUnit A.det) (S : Finset I) (hRows : ∀ i ∉ S, ∀ j, D i j = A i j)
    {K : ℝ} (hK : 0 ≤ K) (hInv : ‖A⁻¹‖ ≤ K) (hQ : ∀ j, ‖crossoverMatrixRow Q j‖ ≤ 1) :
    ‖(Matrix.fromBlocks D P Q (0 : Matrix J J ℂ)).det/A.det‖ ≤
      K^Fintype.card J * Real.exp ((∑ i, ∑ j, ‖P i j‖^2)/2) *
        ∏ i ∈ S, (1+K*‖crossoverMatrixRow (D-A) i‖) := by
  let X := Matrix.fromBlocks (D*A⁻¹) P (Q*A⁻¹) (0 : Matrix J J ℂ)
  let B := Matrix.fromBlocks D P Q (0 : Matrix J J ℂ)
  have hX : X=B*Matrix.fromBlocks A⁻¹ 0 0 (1 : Matrix J J ℂ) := by
    unfold X B
    simp [Matrix.fromBlocks_multiply]
  have hDet : X.det=B.det/A.det := by
    rw [hX,Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv,div_eq_mul_inv]
  let x (i : I) := K*‖crossoverMatrixRow (D-A) i‖
  let y (i : I) := ∑ j, ‖P i j‖^2
  have hSpatial (i : I) : ‖crossoverMatrixRow (D*A⁻¹) i‖ ≤ 1+x i := by
    have h : D*A⁻¹ = 1+(D-A)*A⁻¹ := by
      rw [Matrix.sub_mul,Matrix.mul_nonsing_inv _ hA]
      abel
    rw [h,show crossoverMatrixRow (1+(D-A)*A⁻¹) i =
      crossoverMatrixRow (1:Matrix I I ℂ) i + crossoverMatrixRow ((D-A)*A⁻¹) i from rfl]
    refine (norm_add_le _ _).trans ?_
    rw [norm_crossoverMatrixRow_one,crossoverMatrixRow_mul]
    apply add_le_add_right
    exact ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left hInv (norm_nonneg _))).trans_eq (mul_comm _ _)
  have hTop (i : I) : ‖crossoverMatrixRow X (Sum.inl i)‖ ≤ Real.exp (y i/2)*(1+x i) := by
    have hTopSq : ‖crossoverMatrixRow X (Sum.inl i)‖^2 =
        ‖crossoverMatrixRow (D*A⁻¹) i‖^2+y i := by
      simp only [sq_norm_crossoverMatrixRow,Fintype.sum_sum_type,X,y,Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂]
    have hx₀ : 0 ≤ x i := by unfold x; positivity
    have hy₀ : 0 ≤ y i := by unfold y; positivity
    have hOne : (1:ℝ) ≤ 1+x i := le_add_of_nonneg_right hx₀
    have hSq : 1 ≤ (1+x i)^2 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hOne 2
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hTopSq,mul_pow,← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(y i/2)=y i by norm_num; ring]
    calc
      _ ≤ (1+x i)^2+y i := add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (hSpatial i) 2) _
      _ ≤ (1+y i)*(1+x i)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hSq hy₀]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.add_one_le_exp (y i)).trans_eq' (add_comm (y i) 1)) (by positivity)
  have hBottom (j : J) : ‖crossoverMatrixRow X (Sum.inr j)‖ ≤ K := by
    have hSq : ‖crossoverMatrixRow X (Sum.inr j)‖^2 = ‖crossoverMatrixRow (Q*A⁻¹) j‖^2 := by
      simp only [sq_norm_crossoverMatrixRow,Fintype.sum_sum_type,X,Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,norm_zero,zero_pow (by decide : (2:ℕ)≠0),
        Finset.sum_const_zero,add_zero]
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq,crossoverMatrixRow_mul]
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (hQ j) hInv (norm_nonneg _) (by norm_num)).trans_eq
      (one_mul _))
  have hAll : (∏ i, (1+x i)) = ∏ i ∈ S, (1+x i) := by
    refine (Finset.prod_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
    have hZ : crossoverMatrixRow (D-A) i = 0 := by
      ext j k
      simp only [crossoverMatrixRow,Matrix.of_apply,Matrix.sub_apply,Matrix.zero_apply,hRows i hi,sub_self]
    simp [x,hZ]
  rw [← hDet]
  refine (norm_det_le_crossoverRowProduct X).trans ?_
  rw [Fintype.prod_sum_type]
  calc
    _ ≤ (∏ i, Real.exp (y i/2)*(1+x i))*(∏ _ : J, K) :=
      mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hTop i))
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hBottom j))
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by
          have hx₀ (i : I) : 0 ≤ x i := by unfold x; positivity
          positivity)
    _ = _ := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Real.exp_sum,
        ← Finset.sum_div,hAll,y,x]
      ac_rfl

theorem norm_det_crossoverBorderedDefect_ratio_isometries_le
    (A D : Matrix I I ℂ) (P : Matrix I J ℂ) (Q : Matrix J I ℂ)
    (hA : IsUnit A.det) (S : Finset I) (hRows : ∀ i ∉ S, ∀ j, D i j = A i j)
    {K : ℝ} (hK : 0 ≤ K) (hInv : ‖A⁻¹‖ ≤ K)
    (hP : Pᴴ*P=1) (hQ : Q*Qᴴ=1) :
    ‖(Matrix.fromBlocks D P Q (0 : Matrix J J ℂ)).det/A.det‖ ≤
      K^Fintype.card J * Real.exp ((Fintype.card J:ℝ)/2) *
        ∏ i ∈ S, (1+K*‖crossoverMatrixRow (D-A) i‖) := by
  have hDiag (T : Matrix J I ℂ) (j : J) (hT : T*Tᴴ=1) : (∑ i, ‖T j i‖^2)=1 := by
    have h := congrArg (fun M : Matrix J J ℂ ↦ (M j j).re) hT
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re,Matrix.one_apply_eq,
      Complex.one_re] using h
  have hQrow (j : J) : ‖crossoverMatrixRow Q j‖≤1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [sq_norm_crossoverMatrixRow,hDiag Q j hQ,one_pow]
  have hPcol (j : J) : (∑ i, ‖P i j‖^2)=1 := by
    have h := hDiag Pᴴ j (by simpa only [Matrix.conjTranspose_conjTranspose] using hP)
    simpa only [Matrix.conjTranspose_apply,norm_star] using h
  have hTotal : (∑ i, ∑ j, ‖P i j‖^2)=(Fintype.card J:ℝ) := by
    rw [Finset.sum_comm]
    simp only [hPcol,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact (norm_det_crossoverBorderedDefect_ratio_le A D P Q hA S hRows hK hInv hQrow).trans_eq
    (by rw [hTotal])

end NHBandPoisson
