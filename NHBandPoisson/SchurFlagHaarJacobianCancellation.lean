module

public import NHBandPoisson.SchurFlagHaarNormalization
public import NHBandPoisson.SchurFlagUpperConjugation

/-! The affine Haar weight cancels the upper-triangular change of basis
and the determinant from the Gaussian row densities. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise ENNReal BigOperators

namespace NHBandPoisson

variable {k : ℕ}

private def schurFlagStrictPrefixEquiv (j : Fin k) : Fin j.val ≃ {i : Fin k // i < j} where
  toFun i := ⟨⟨i.val,i.isLt.trans j.isLt⟩,i.isLt⟩
  invFun i := ⟨i.val.val,i.property⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

private def schurFlagStrictTranspose (k : ℕ) :
    (Σ j : Fin k, {i : Fin k // i < j}) ≃ FlagLowerEntry k where
  toFun p := ⟨p.2.val,p.1,p.2.property⟩
  invFun p := ⟨p.2.val,p.1,p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem prod_schurFlagStrictPrefix (v : Fin k → ℝ) :
    (∏ j : Fin k, ∏ i : Fin j.val, v (flagPrefixIndex j (Fin.castSucc i))) =
      ∏ p : FlagLowerEntry k, v p.1 := by
  let e := (Equiv.sigmaCongrRight schurFlagStrictPrefixEquiv).trans (schurFlagStrictTranspose k)
  calc
    _ = ∏ p : Σ j : Fin k, Fin j.val, v (flagPrefixIndex p.1 (Fin.castSucc p.2)) :=
      (Fintype.prod_sigma (fun p : Σ j : Fin k, Fin j.val ↦ v (flagPrefixIndex p.1 (Fin.castSucc p.2)))).symm
    _ = _ := e.prod_comp (fun p : FlagLowerEntry k ↦ v p.1)

private theorem prod_schurFlagStrictLast (v : Fin k → ℝ) :
    (∏ p : FlagLowerEntry k, v p.2.val) = ∏ j : Fin k, (v j)^j.val := by
  let e := (Equiv.sigmaCongrRight schurFlagStrictPrefixEquiv).trans (schurFlagStrictTranspose k)
  rw [← e.prod_comp (fun p : FlagLowerEntry k ↦ v p.2.val),Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  change (∏ _ : Fin j.val, v j) = (v j)^j.val
  simp

theorem schurFlagHaarGramWeight_eq_upperJacobian
    (m : ℕ) (T : Matrix (Fin k) (Fin k) ℂ) (hT : T.IsUpperTriangular) (hDet : T.det ≠ 0) :
    schurFlagHaarGramWeight m T = ‖T.det‖ ^ (2*(k+m)) *
      |LinearMap.det ((schurFlagUpperConjugationMap T T⁻¹).restrictScalars ℝ)| := by
  let v (j : Fin k) := ‖T j j‖ ^ 2
  let A := ∏ p : FlagLowerEntry k, v p.1
  let B := ∏ p : FlagLowerEntry k, v p.2.val
  have hPos (j : Fin k) : 0 < v j := sq_pos_of_pos (norm_pos_iff.mpr (hT.det_ne_zero_iff.mp hDet j))
  have hB : B ≠ 0 := (Finset.prod_pos (fun p _ ↦ hPos p.2.val)).ne'
  have hPrefix (j : Fin k) :
      ‖(T.submatrix (flagPrefixIndex j) (flagPrefixIndex j)).det‖ ^ 2 =
        (∏ i : Fin j.val, v (flagPrefixIndex j (Fin.castSucc i))) * v j := by
    have hTri : (T.submatrix (flagPrefixIndex j) (flagPrefixIndex j)).IsUpperTriangular :=
      fun _ _ h ↦ hT h
    rw [Matrix.det_of_isUpperTriangular hTri,norm_prod,← Finset.prod_pow]
    change (∏ i : Fin (j.val+1), v (flagPrefixIndex j i)) = _
    rw [Fin.prod_univ_castSucc,flagPrefixIndex_last]
  have hPow : (∏ j : Fin k, v j) *
      (∏ j : Fin k, (v j) ^ schurFlagColumnExponent (m := m) j) * B =
      ∏ j : Fin k, (v j) ^ (k+m) := by
    rw [show B = _ from prod_schurFlagStrictLast v,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← pow_succ',← pow_add]
    congr 1
    change m + (k-1-j.val) + 1 + j.val = k+m
    have h := j.isLt
    omega
  have hDetPow : (∏ j : Fin k, (v j) ^ (k+m)) = ‖T.det‖ ^ (2*(k+m)) := by
    rw [Finset.prod_pow,Matrix.det_of_isUpperTriangular hT,norm_prod,pow_mul]
    congr 1
    rw [← Finset.prod_pow]
  have hJac : |LinearMap.det ((schurFlagUpperConjugationMap T T⁻¹).restrictScalars ℝ)| = A / B := by
    rw [abs_det_schurFlagUpperConjugationMap T hT hDet]
    simp only [div_pow]
    exact Finset.prod_div_distrib _ _
  rw [hJac,← hDetPow]
  rw [← mul_div_assoc]
  apply (eq_div_iff hB).mpr
  unfold schurFlagHaarGramWeight
  simp_rw [hPrefix]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,prod_schurFlagStrictPrefix]
  change (A * (∏ j : Fin k, v j)) * (∏ j : Fin k, (v j) ^ schurFlagColumnExponent (m := m) j) *
    B = (∏ j : Fin k, (v j) ^ (k+m)) * A
  rw [← hPow]
  ac_rfl

end NHBandPoisson
