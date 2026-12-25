module

public import NHBandPoisson.GinibreFrameRowMeanShift

/-! The diagonal entries of the row shift weights are exponentials of differences of log prefixes. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "M" => Matrix I I ℂ
local notation "U" => Mˣ

theorem ginibreLowerTriangular_mul_diag (A B : M)
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) (j : I) :
    (A*B) j j=A j j * B j j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single j ?_ (by simp)
  intro i _ hne
  rcases lt_or_gt_of_ne hne with h | h
  · rw [hB h,mul_zero]
  · rw [hA h,zero_mul]

theorem ginibreLowerTriangular_ordered_prod (B : Fin n → U) (a : Fin n → I → ℝ)
    (hB : ∀ i, ((B i:M)).IsLowerTriangular)
    (ha : ∀ i j, (B i:M) j j=Complex.ofReal (Real.exp (a i j))) :
    (((List.ofFn B).prod:U):M).IsLowerTriangular ∧
      ∀ j, (((List.ofFn B).prod:U):M) j j=Complex.ofReal (Real.exp (∑ i, a i j)) := by
  induction n with
  | zero => simp [List.ofFn_zero,Matrix.blockTriangular_one]
  | succ n ih =>
    obtain ⟨hT,hD⟩ := ih (fun i ↦ B i.succ) (fun i ↦ a i.succ)
      (fun i ↦ hB i.succ) (fun i j ↦ ha i.succ j)
    rw [List.ofFn_succ,List.prod_cons,Units.val_mul]
    refine ⟨(hB 0).mul hT,fun j ↦ ?_⟩
    rw [ginibreLowerTriangular_mul_diag _ _ (hB 0) hT,ha,hD,← Complex.ofReal_mul,
      Fin.sum_univ_succ,Real.exp_add]

theorem ginibreFrameRowPrefixWeight_lower_and_diag (B : Fin n → U) (d : Fin n → ℝ)
    (a : Fin n → I → ℝ) (hB : ∀ i, ((B i:M)).IsLowerTriangular)
    (ha : ∀ i j, (B i:M) j j=Complex.ofReal (Real.exp (a i j))) (i : Fin n) :
    (ginibreFrameRowPrefixWeight B d i).IsLowerTriangular ∧
      ∀ j, ginibreFrameRowPrefixWeight B d i j j=Complex.ofReal (Real.exp
        ((∑ s, ginibreFramePrefix d i s) - ∑ s, ginibreFramePrefix (fun l ↦ a l j) i s)) := by
  let C := (List.ofFn (ginibreFramePrefix B i)).prod
  let D := ∑ s, ginibreFramePrefix d i s
  obtain ⟨hT,hD⟩ := ginibreLowerTriangular_ordered_prod
    (ginibreFramePrefix B i) (ginibreFramePrefix a i) (fun _ ↦ hB _) (fun _ j ↦ ha _ j)
  have hU : IsUnit (C:M) := C.isUnit
  let _ : Invertible (C:M) := hU.invertible
  have hInv := Matrix.blockTriangular_inv_of_blockTriangular hT
  let Cinv : M := (C⁻¹:U).val
  have hTri : Cinv.IsLowerTriangular := by
    change ((C⁻¹:U).val : M).IsLowerTriangular
    rw [Matrix.coe_units_inv]
    exact hInv
  change ((Complex.ofReal (Real.exp D)) • Cinv).IsLowerTriangular ∧ _
  refine ⟨fun j l hjl ↦ ?_,fun j ↦ ?_⟩
  · rw [Matrix.smul_apply, hTri hjl, smul_zero]
  · let A := ∑ s, ginibreFramePrefix (fun l ↦ a l j) i s
    have hProd : (C:M) * (C⁻¹:U).val = 1 := by
      exact congrArg Units.val (mul_inv_cancel C)
    have hdj : (C:M) j j=Complex.ofReal (Real.exp A) := hD j
    have hEq : Complex.ofReal (Real.exp A)*Cinv j j=1 := by
      rw [← hdj,← ginibreLowerTriangular_mul_diag _ _ hT hTri,hProd,Matrix.one_apply_eq]
    have hDiag : Cinv j j=Complex.ofReal (Real.exp (-A)) := by
      have he : Complex.ofReal (Real.exp A)*Complex.ofReal (Real.exp (-A))=1 := by
        rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero A)) (hEq.trans he.symm)
    change ((Complex.ofReal (Real.exp D)) • Cinv) j j=Complex.ofReal (Real.exp (D-A))
    rw [Matrix.smul_apply,smul_eq_mul,hDiag,← Complex.ofReal_mul,← Real.exp_add,sub_eq_add_neg]

end NHBandPoisson
