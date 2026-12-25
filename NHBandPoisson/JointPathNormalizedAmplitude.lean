module

public import NHBandPoisson.JointPathAmplitudeBasis

/-! Normalized path-edge coordinates under both mass constraints. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathAmplitudeEntryScale (u t : Fin (n+1) → ℝ) (i j : Fin (n+1)) : ℂ :=
  (Real.sqrt (u i):ℂ)*(Real.sqrt (t j):ℂ)

noncomputable def pathAmplitudeEdgeNormSq (u t : Fin (n+1) → ℝ) (e : Fin n) : ℝ :=
  (u e.castSucc*t e.succ)⁻¹+(u e.succ*t e.castSucc)⁻¹

noncomputable def pathNormalizedAmplitudeEdge (u t : Fin (n+1) → ℝ) (e : Fin n) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j ↦ pathEdgeBalanceMatrix e i j/
    ((Real.sqrt (pathAmplitudeEdgeNormSq u t e):ℂ)*pathAmplitudeEntryScale u t i j)

theorem pathAmplitudeEntryScale_ne_zero {u t : Fin (n+1) → ℝ} (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i)
    (i j : Fin (n+1)) : pathAmplitudeEntryScale u t i j≠0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (hu i)).ne')
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (ht j)).ne')

theorem pathAmplitudeEdgeNormSq_pos {u t : Fin (n+1) → ℝ} (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i)
    (e : Fin n) : 0<pathAmplitudeEdgeNormSq u t e := by
  unfold pathAmplitudeEdgeNormSq
  exact add_pos (inv_pos.mpr (mul_pos (hu _) (ht _))) (inv_pos.mpr (mul_pos (hu _) (ht _)))

theorem pathNormalizedAmplitudeEdge_supported (u t : Fin (n+1) → ℝ) (e : Fin n) (i j : Fin (n+1))
    (h : ¬OpenAdjacent i j) : pathNormalizedAmplitudeEdge u t e i j=0 := by
  rw [pathNormalizedAmplitudeEdge,Matrix.of_apply,pathEdgeBalanceMatrix_supported _ _ _ h,zero_div]

theorem sq_norm_pathNormalizedAmplitudeEdge (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) (e : Fin n) (i j : Fin (n+1)) :
    ‖pathNormalizedAmplitudeEdge u t e i j‖^2=
      ‖pathEdgeBalanceMatrix e i j‖^2/(pathAmplitudeEdgeNormSq u t e*(u i*t j)) := by
  rw [pathNormalizedAmplitudeEdge,Matrix.of_apply,norm_div,div_pow]
  congr 1
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (pathAmplitudeEdgeNormSq_pos hu ht e).le]
  unfold pathAmplitudeEntryScale
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hu i).le,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (ht j).le]

theorem sq_norm_pathNormalizedAmplitudeEdge_offDiagonal_sum (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) (e : Fin n) :
    ‖pathNormalizedAmplitudeEdge u t e e.castSucc e.succ‖^2+
      ‖pathNormalizedAmplitudeEdge u t e e.succ e.castSucc‖^2=1 := by
  rw [sq_norm_pathNormalizedAmplitudeEdge u t hu ht,sq_norm_pathNormalizedAmplitudeEdge u t hu ht,
    pathEdgeBalanceMatrix_symmetric e e.succ e.castSucc,pathEdgeBalanceMatrix_forward,ite_eq_left rfl,
    norm_neg,norm_one,one_pow]
  let d := pathAmplitudeEdgeNormSq u t e
  have hd := pathAmplitudeEdgeNormSq_pos hu ht e
  change 1/(d*(u e.castSucc*t e.succ))+1/(d*(u e.succ*t e.castSucc))=1
  have hInv (a : ℝ) (ha : a≠0) : 1/(d*a)=d⁻¹*a⁻¹ := by field_simp [hd.ne',ha]
  rw [hInv _ (mul_ne_zero (hu _).ne' (ht _).ne'),
    hInv _ (mul_ne_zero (hu _).ne' (ht _).ne'),← mul_add]
  change d⁻¹*d=1
  exact inv_mul_cancel₀ hd.ne'

theorem sq_norm_pathNormalizedAmplitudeEdge_diagonal_le (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) (e : Fin n) :
    ‖pathNormalizedAmplitudeEdge u t e e.castSucc e.castSucc‖^2≤t e.succ/t e.castSucc ∧
      ‖pathNormalizedAmplitudeEdge u t e e.succ e.succ‖^2≤t e.castSucc/t e.succ := by
  have hNe : e.succ≠e.castSucc := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_succ,Fin.val_castSucc] at hv
    omega
  have h (i j : Fin (n+1)) (hh : (u i*t j)⁻¹≤pathAmplitudeEdgeNormSq u t e) :
      1/(pathAmplitudeEdgeNormSq u t e*(u i*t i))≤t j/t i := by
    have hD : 0<pathAmplitudeEdgeNormSq u t e := pathAmplitudeEdgeNormSq_pos hu ht e
    calc
      _ ≤ 1/((u i*t j)⁻¹*(u i*t i)) :=
        div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (inv_pos.mpr (mul_pos (hu i) (ht j))) (mul_pos (hu i) (ht i)))
          (mul_le_mul_of_nonneg_right hh (mul_nonneg (hu i).le (ht i).le))
      _ = _ := by field_simp [(hu i).ne',(ht i).ne',(ht j).ne']
  constructor
  · rw [sq_norm_pathNormalizedAmplitudeEdge u t hu ht]
    simp only [pathEdgeBalanceMatrix,Matrix.vecMulVec_apply,pathEdgeDifferenceVector,eq_self,ite_true,
      one_mul,norm_one,one_pow]
    exact h _ _ (le_add_of_nonneg_right (inv_nonneg.mpr (mul_nonneg (hu _).le (ht _).le)))
  · rw [sq_norm_pathNormalizedAmplitudeEdge u t hu ht]
    simp only [pathEdgeBalanceMatrix,Matrix.vecMulVec_apply,pathEdgeDifferenceVector,ite_eq_right hNe,
      eq_self,ite_true,neg_mul_neg,one_mul,norm_one,one_pow]
    exact h _ _ (le_add_of_nonneg_left (inv_nonneg.mpr (mul_nonneg (hu _).le (ht _).le)))

end NHBandPoisson
