module

public import NHBandPoisson.QuadraticOpenBulkBoundary
public import NHBandPoisson.FlatScoreInverseCoordinate

/-! The inverse precision changes in one direction with uniformly bounded
sum of absolute coordinates. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem flatScorePrecision_quadratic_le_two {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    v ⬝ᵥ (flatScorePrecision q ℓ *ᵥ v) ≤ 2 * ∑ i, v i ^ 2 := by
  let X := ∑ i, v i ^ 2
  let Y := ∑ i, (v i - v ((finRotate ℓ).symm i)) ^ 2
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY₁ : Y ≤ 4 * X := by
    calc
      _ ≤ ∑ i, 2 * (v i ^ 2 + v ((finRotate ℓ).symm i) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith only [sq_nonneg (v i + v ((finRotate ℓ).symm i))]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib,
          Equiv.sum_comp (finRotate ℓ).symm (fun i ↦ v i ^ 2)]
        change 2 * (X + X) = 4 * X
        ring
  have he : v ⬝ᵥ (flatScorePrecision q ℓ *ᵥ v) = 2 * quadraticRingEnergy q v := by
    rw [flatScorePrecision_mulVec, quadraticRingEnergy]
    change (∑ i, v i * flatScoreLinear q ℓ v i) = _
    ring
  rw [he, quadraticRingEnergy_eq]
  change 2 * ((1 - q) / 3 * X + (2 * q - 1) / 18 * Y) ≤ 2 * X
  have ha := mul_le_mul_of_nonneg_right (show (1 - q) / 3 ≤ 1 / 3 by linarith only [hq]) hX
  have hb := mul_le_mul_of_nonneg_right (show (2 * q - 1) / 18 ≤ 1 / 18 by linarith only [hq']) hY
  linarith only [ha, hb, hY₁, hX]

theorem inverse_rank_one_update {I : Type*} [Fintype I] [DecidableEq I]
    {R O : Matrix I I ℝ} (hR : R.PosDef) (hO : O.PosDef)
    (b : ℝ) (d : I → ℝ) (he : R = O + b • Matrix.vecMulVec d d) :
    let v := R⁻¹ *ᵥ d
    let τ := 1 - b * (d ⬝ᵥ v)
    O⁻¹ - R⁻¹ = (b / τ) • Matrix.vecMulVec v v := by
  let v := R⁻¹ *ᵥ d
  let τ := 1 - b * (d ⬝ᵥ v)
  have hRd := (Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit
  have hOd := (Matrix.isUnit_iff_isUnit_det _).mp hO.isUnit
  have hRv : R *ᵥ v = d := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRd, Matrix.one_mulVec]
  have hOv : O *ᵥ v = τ • d := by
    have h := hRv
    rw [he, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec] at h
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hi
    change (O *ᵥ v) i = τ * d i
    dsimp [τ]
    linarith only [hi]
  have hτ : τ ≠ 0 := by
    intro hn
    have hv : v = 0 := by
      have h := congrArg (fun w ↦ O⁻¹ *ᵥ w) hOv
      rw [hn, zero_smul, Matrix.mulVec_zero, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hOd, Matrix.one_mulVec] at h
      exact h
    simp [τ, hv] at hn
  have hU : O⁻¹ *ᵥ d = τ⁻¹ • v := by
    have h := congrArg (fun w ↦ O⁻¹ *ᵥ w) hOv
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hOd, Matrix.one_mulVec] at h
    rw [h, smul_smul, inv_mul_cancel₀ hτ, one_smul]
  have hSym := Matrix.isHermitian_iff_isSymm.mp hR.inv.isHermitian
  have hV : d ᵥ* R⁻¹ = v := by
    rw [← Matrix.mulVec_transpose, hSym.eq]
  have hDelta : R - O = b • Matrix.vecMulVec d d := by rw [he, add_sub_cancel_left]
  change O⁻¹ - R⁻¹ = (b / τ) • Matrix.vecMulVec v v
  calc
    _ = O⁻¹ * ((R - O) * R⁻¹) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_nonsing_inv _ hRd, Matrix.mul_one,
        ← Matrix.mul_assoc O⁻¹ O R⁻¹, Matrix.nonsing_inv_mul _ hOd, Matrix.one_mul]
    _ = _ := by
      rw [hDelta, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec,
        hU, hV, Matrix.smul_vecMulVec, smul_smul, div_eq_mul_inv]

/-- The open and cyclic inverse precisions differ by one outer product with
a uniformly bounded direction and coefficient. -/
theorem exists_open_bulk_inverse_boundary_update {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    ∃ (u : Fin (n + 1) → ℝ) (t : ℝ),
      (quadraticOpenBulkPrecision q n)⁻¹ - (flatScorePrecision q (n + 1))⁻¹ =
        t • Matrix.vecMulVec u u ∧ (∑ i, u i) = 0 ∧ (∑ i, |u i|) ≤ 9 / (1 - q) ∧ |t| ≤ 1 / (1 - q) := by
  let δ := 1 - q
  let R := flatScorePrecision q (n + 1)
  let O := quadraticOpenBulkPrecision q n
  let d := openIncrementClosingDirection n
  let b := (2 * q - 1) / 9
  let u := R⁻¹ *ᵥ d
  let τ := 1 - b * (d ⬝ᵥ u)
  have hδ : 0 < δ := sub_pos.mpr hq'
  have hδ₁ : δ ≤ 1 := sub_le_self _ hq
  have hqδ : q ≤ 1 - δ := by unfold δ; linarith
  have hR := posDef_flatScorePrecision hq hδ hδ₁ hqδ (n + 1)
  have hO := posDef_quadraticOpenBulkPrecision hq hq' n
  have hE := flatScorePrecision_eq_open_bulk_add_boundary hq hq' n
  have hRu : R *ᵥ u = d := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit),
      Matrix.one_mulVec]
  have he : flatScoreLinear q (n + 1) u = d :=
    (flatScorePrecision_mulVec q u).symm.trans hRu
  refine ⟨u, b / τ, inverse_rank_one_update hR hO b d hE, ?_, ?_, ?_⟩
  · have hs := sum_flatScoreLinear q u
    rw [he] at hs
    have hd : (∑ i, d i) = 0 := by
      simp only [d, openIncrementClosingDirection, Pi.sub_apply, Finset.sum_sub_distrib,
        Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
    rw [hd] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (by linarith only [hq'])
  · have h := mul_sum_abs_le_sum_abs_flatScoreLinear hq hδ.le hδ₁ hqδ u
    rw [he] at h
    have hD := sum_abs_openIncrementClosingDirection_le n
    apply (le_div_iff₀ hδ).mpr
    linarith only [h, hD]
  · have hOu : O *ᵥ u = τ • d := by
      have hr := hRu
      change flatScorePrecision q (n + 1) *ᵥ u = d at hr
      rw [hE, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec] at hr
      ext i
      have hi := congrFun hr i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hi
      dsimp [τ, d, b]
      linarith only [hi]
    have hτ : δ / 9 ≤ τ := by
      by_cases hu : u = 0
      · simp only [τ, hu, dotProduct_zero, mul_zero, sub_zero]
        linarith only [hδ₁]
      · let X := ∑ i, u i ^ 2
        have hX : 0 < X := by
          by_contra! h
          apply hu
          funext i
          have hi := Finset.single_le_sum (f := fun j ↦ u j ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
          change u i = 0
          nlinarith only [hi.trans h]
        have hd : u ⬝ᵥ d ≤ 2 * X := by
          rw [← hRu]
          exact flatScorePrecision_quadratic_le_two hq hq'.le u
        have hdr : 0 < u ⬝ᵥ d := by
          rw [← hRu]
          exact (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hu
        have ho := quadraticOpenBulkPrecision_coercive q n u
        have hc : 2 * δ / 9 ≤ min (2 * (1 - q) / 3) (2 * (1 + q) / 9) := by
          exact le_min (by dsimp [δ]; linarith only [hq']) (by dsimp [δ]; linarith only [hq])
        have hLo := (mul_le_mul_of_nonneg_right hc hX.le).trans ho
        change (2 * δ / 9) * X ≤ u ⬝ᵥ (O *ᵥ u) at hLo
        rw [hOu, dotProduct_smul, smul_eq_mul] at hLo
        have hτ₀ : 0 < τ :=
          pos_of_mul_pos_left ((mul_pos (by positivity : 0 < 2 * δ / 9) hX).trans_le hLo) hdr.le
        have hs := hLo.trans (mul_le_mul_of_nonneg_left hd hτ₀.le)
        have ht : (δ / 9) * X ≤ τ * X := by linarith only [hs]
        exact le_of_mul_le_mul_right ht hX
    have hτ₀ : 0 < τ := (show 0 < δ / 9 by positivity).trans_le hτ
    have hb : |b| ≤ 1 / 9 := by
      apply abs_le.mpr
      constructor <;> unfold b <;> linarith only [hq, hq']
    rw [abs_div, abs_of_pos hτ₀]
    calc
      _ ≤ (1 / 9) / τ := div_le_div_of_nonneg_right hb hτ₀.le
      _ ≤ (1 / 9) / (δ / 9) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hτ
      _ = _ := by
        change _ = 1 / δ
        field_simp [hδ.ne']

end NHBandPoisson
