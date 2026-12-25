module

public import NHBandPoisson.GinibreKernel

/-! Hadamard's inequality gives the exponential-in-order bound
on the Ginibre factorial densities needed in §12.2. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

theorem re_det_le_prod_re_diagonal_of_posSemidef {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.PosSemidef) :
    M.det.re ≤ ∏ i, (M i i).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a := M 0 0
    have ha := Complex.nonneg_iff.mp (hM.diag_nonneg (i := 0))
    by_cases ha₀ : a = 0
    · have hV : M *ᵥ (Pi.single 0 1) = 0 :=
        (hM.dotProduct_mulVec_zero_iff (x := Pi.single 0 1)).mp (by simpa [a] using ha₀)
      have hDet : M.det = 0 := det_eq_zero_of_column_eq_zero 0 fun i ↦ by
        simpa using congrFun hV i
      rw [hDet,Complex.zero_re]
      exact Finset.prod_nonneg fun i _ ↦ (Complex.nonneg_iff.mp (hM.diag_nonneg (i := i))).1
    · let e : Fin 1 ⊕ Fin k ≃ Fin (k+1) :=
        finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
      have he₀ (i : Fin 1) : e (.inl i) = 0 := by
        have : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      have he₁ (i : Fin k) : e (.inr i) = i.succ := by
        apply Fin.ext
        change 1+i.val = i.val+1
        omega
      let A : Matrix (Fin 1) (Fin 1) ℂ := diagonal fun _ ↦ a
      let B : Matrix (Fin 1) (Fin k) ℂ := .of fun _ j ↦ M 0 j.succ
      let D := M.submatrix Fin.succ Fin.succ
      have hBlock : M.submatrix e e = fromBlocks A B Bᴴ D := by
        ext (i | i) (j | j)
        · have hij : i = j := Subsingleton.elim _ _
          simp [he₀,A,hij,a]
        · simp [he₀,he₁,B]
        · simpa [he₀,he₁,B] using (hM.isHermitian.apply i.succ 0).symm
        · simp [he₁,D]
      have ha' : 0 < a := lt_of_le_of_ne hM.diag_nonneg (Ne.symm ha₀)
      have hA : A.PosDef := posDef_diagonal_iff.mpr fun _ ↦ ha'
      let _ : Invertible A := hA.isUnit.invertible
      let S := D - Bᴴ * A⁻¹ * B
      have hS : S.PosSemidef :=
        (Matrix.PosDef.fromBlocks₁₁ B D hA).mp (hBlock ▸ hM.submatrix e)
      have hDet : M.det = a*S.det := by
        rw [← det_submatrix_equiv_self e,hBlock,det_fromBlocks₁₁,invOf_eq_nonsing_inv,det_fin_one]
        simp [A,S]
      have hLoss : (Bᴴ * A⁻¹ * B).PosSemidef := hA.posSemidef.inv.conjTranspose_mul_mul_same B
      have hDiag (i : Fin k) : (S i i).re ≤ (M i.succ i.succ).re := by
        have h := (Complex.nonneg_iff.mp (hLoss.diag_nonneg (i := i))).1
        change (M i.succ i.succ - (Bᴴ * A⁻¹ * B) i i).re ≤ _
        rw [Complex.sub_re]
        exact sub_le_self _ h
      have hProd : (∏ i, (S i i).re) ≤ ∏ i : Fin k, (M i.succ i.succ).re :=
        Finset.prod_le_prod₀ (fun i _ ↦ (Complex.nonneg_iff.mp (hS.diag_nonneg (i := i))).1)
          (fun i _ ↦ hDiag i)
      rw [hDet,Complex.mul_re,← ha.2,zero_mul,sub_zero,Fin.prod_univ_succ]
      exact mul_le_mul_of_nonneg_left ((ih S hS).trans hProd) ha.1

theorem ginibreFactorialDensity_le {k : ℕ} (u : Fin k → ℂ) :
    ginibreFactorialDensity u ≤ (Real.pi⁻¹)^k := by
  refine (re_det_le_prod_re_diagonal_of_posSemidef _ (ginibreKernelMatrix_posSemidef u)).trans_eq ?_
  simp [ginibreKernelMatrix,ginibreKernel_diagonal,← Complex.ofReal_inv]

theorem continuous_ginibreFactorialDensity (k : ℕ) :
    Continuous (fun u : Fin k → ℂ ↦ ginibreFactorialDensity u) :=
  Complex.continuous_re.comp
    ((continuous_matrix fun i j ↦ continuous_ginibreKernel.comp
      ((continuous_apply i).prodMk (continuous_apply j))).matrix_det)

end NHBandPoisson
