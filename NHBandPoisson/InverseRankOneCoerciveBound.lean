module

public import NHBandPoisson.QuadraticOpenBulkInverseBoundary

/-! Uniform bounds for the coefficient and absolute-coordinate norm
in a coercive rank-one inverse update. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem exists_inverse_rank_one_update_bound {I : Type*} [Fintype I] [DecidableEq I]
    {R O : Matrix I I ℝ} (hR : R.PosDef) (hO : O.PosDef) (b : ℝ) (d : I → ℝ)
    (he : R = O + b • Matrix.vecMulVec d d) {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hLo : ∀ x, c * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (O *ᵥ x))
    (hHi : ∀ x, x ⬝ᵥ (R *ᵥ x) ≤ C * ∑ i, x i ^ 2) :
    ∃ t : ℝ, O⁻¹ - R⁻¹ = t • Matrix.vecMulVec (R⁻¹ *ᵥ d) (R⁻¹ *ᵥ d) ∧ |t| ≤ |b| * C / c := by
  let v := R⁻¹ *ᵥ d
  let τ := 1 - b * (d ⬝ᵥ v)
  have hC : 0 < C := hc.trans_le hcC
  have hRv : R *ᵥ v = d := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit),
      Matrix.one_mulVec]
  have hOv : O *ᵥ v = τ • d := by
    have h := hRv
    rw [he, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec] at h
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hi
    change (O *ᵥ v) i = τ * d i
    dsimp only [τ]
    linarith only [hi]
  have hτ : c / C ≤ τ := by
    by_cases hv : v = 0
    · simp only [τ, hv, dotProduct_zero, mul_zero, sub_zero]
      exact (div_le_one hC).mpr hcC
    · let X := ∑ i, v i ^ 2
      have hX : 0 < X := by
        by_contra! h
        apply hv
        funext i
        have hi := Finset.single_le_sum (f := fun j ↦ v j ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        change v i = 0
        nlinarith only [hi.trans h]
      have hd : 0 < v ⬝ᵥ d := by
        rw [← hRv]
        exact (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hv
      have hL := hLo v
      rw [hOv, dotProduct_smul, smul_eq_mul] at hL
      have hT : 0 < τ := pos_of_mul_pos_left ((mul_pos hc hX).trans_le hL) hd.le
      have hD : v ⬝ᵥ d ≤ C * X := hRv ▸ hHi v
      have hB := hL.trans (mul_le_mul_of_nonneg_left hD hT.le)
      apply (div_le_iff₀ hC).mpr
      exact le_of_mul_le_mul_right (by nlinarith only [hB] : c * X ≤ (τ * C) * X) hX
  have ht : 0 < τ := (div_pos hc hC).trans_le hτ
  refine ⟨b / τ, inverse_rank_one_update hR hO b d he, ?_⟩
  rw [abs_div, abs_of_pos ht]
  calc
    _ ≤ |b| / (c / C) := div_le_div_of_nonneg_left (abs_nonneg _) (div_pos hc hC) hτ
    _ = _ := by field_simp [hc.ne', hC.ne']

theorem sum_abs_vecMulVec_mulVec_le {I : Type*} [Fintype I] (v x : I → ℝ) :
    (∑ i, |(Matrix.vecMulVec v v *ᵥ x) i|) ≤ (∑ i, |v i|) ^ 2 * ∑ i, |x i| := by
  have hdot : |v ⬝ᵥ x| ≤ (∑ i, |v i|) * ∑ i, |x i| := by
    unfold dotProduct
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j))
      (Finset.mem_univ i)) (abs_nonneg _)
  rw [Matrix.vecMulVec_mulVec]
  simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, abs_mul, ← Finset.sum_mul]
  calc
    _ ≤ (∑ i, |v i|) * ((∑ i, |v i|) * ∑ i, |x i|) :=
      mul_le_mul_of_nonneg_left hdot (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    _ = _ := by ring

theorem sum_abs_matrix_add_rank_one_mulVec_le {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (v x : I → ℝ) (t : ℝ) :
    (∑ i, |((A + t • Matrix.vecMulVec v v) *ᵥ x) i|) ≤
      (∑ i, |(A *ᵥ x) i|) + |t| * (∑ i, |v i|) ^ 2 * ∑ i, |x i| := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec]
  calc
    _ ≤ ∑ i, (|(A *ᵥ x) i| + |(t • (Matrix.vecMulVec v v *ᵥ x)) i|) :=
      Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
    _ = (∑ i, |(A *ᵥ x) i|) + |t| * ∑ i, |(Matrix.vecMulVec v v *ᵥ x) i| := by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_abs_vecMulVec_mulVec_le v x) (abs_nonneg t))

end NHBandPoisson
