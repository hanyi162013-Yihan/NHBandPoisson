module

public import NHBandPoisson.RevisedCoreMatrixMean
public import NHBandPoisson.ComplexUnitaryHaar
public import NHBandPoisson.BlockUnitary

/-! The inverse of the completed matrix is invariant under mixing the W
source columns at either end. Using a flat unitary column with independent
signs turns an ℓ² estimate on one row into an ℓ¹ estimate without a loss
in the final bandwidth power. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W : ℕ}

/-- Common unitary rotation of the two sets of source columns suffices. -/
def RevisedCoreEndRotations (μ : Measure (BandMatrix W 2)) : Prop :=
  ∀ U : ComplexUnitary (Fin W),
    MeasurePreserving (fun Y ↦ Y * diagonalBlockMatrix (fun _ ↦ U.val)) μ μ

theorem revisedCore_flat_unitary (hW : 0 < W) (σ : Fin W → Bool) (i : Fin W) :
    ∃ U : ComplexUnitary (Fin W), ∀ k : Fin W,
      (Real.sqrt W:ℂ) * U.val k i = revisedCoreSign σ k := by
  let v (k : Fin W) := revisedCoreSign σ k / (Real.sqrt W:ℂ)
  have hw : 0 < (W:ℝ) := by positivity
  have h0 : (Real.sqrt W:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hw).ne'
  have hv : directionLengthSq v = 1 := by
    have he (k : Fin W) : ‖v k‖^2 = 1/(W:ℝ) := by
      have hs : ‖revisedCoreSign σ k‖ = 1 := by unfold revisedCoreSign; split <;> simp
      rw [show v k = _ from rfl,norm_div,hs,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt hw.le,one_pow]
    simp only [directionLengthSq,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hi : directionLengthSq (Pi.single i (1 : ℂ)) = 1 := by
    rw [directionLengthSq,Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp
  obtain ⟨U,hU⟩ := exists_complexUnitary_mulVec_eq hi hv
  rw [Matrix.mulVec_single_one] at hU
  refine ⟨U,fun k ↦ ?_⟩
  change (Real.sqrt W:ℂ) * U.val.col i k = _
  rw [hU]
  unfold v
  field_simp

theorem revisedCore_sign_rotation (hW : 0 < W) (μ : Measure (BandMatrix W 2))
    (h : RevisedCoreEndRotations μ) (j : Site W 2) (b : Fin 2) (i : Fin W)
    (σ : Fin W → Bool) :
    (∫⁻ Y, ENNReal.ofReal ‖∑ k : Fin W, revisedCoreSign σ k • Y j (b,k)‖ ∂μ) =
      ENNReal.ofReal (Real.sqrt W) * ∫⁻ Y, ENNReal.ofReal ‖Y j (b,i)‖ ∂μ := by
  obtain ⟨U,hU⟩ := revisedCore_flat_unitary hW σ i
  let D : BandMatrix W 2 := diagonalBlockMatrix (fun _ ↦ U.val)
  have he (Y : BandMatrix W 2) :
      ∑ k : Fin W, revisedCoreSign σ k • Y j (b,k) = (Real.sqrt W:ℂ) * (Y*D) j (b,i) := by
    change _ = (Real.sqrt W:ℂ) * extractBlock (Y*D) j.1 b j.2 i
    rw [extractBlock_mul_diagonalBlockMatrix,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change revisedCoreSign σ k * Y j (b,k) = (Real.sqrt W:ℂ) * (Y j (b,k) * U.val k i)
    rw [← hU]
    ring
  have hm : Measurable (fun Y : BandMatrix W 2 ↦ ENNReal.ofReal ‖Y j (b,i)‖) :=
    (measurable_id.eval_matrix (i:=j) (j:=(b,i))).norm.ennreal_ofReal
  simp_rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact congrArg (ENNReal.ofReal (Real.sqrt W) * ·) ((h U).lintegral_comp hm)

theorem revisedCore_block_spread (hW : 0 < W) (μ : Measure (BandMatrix W 2))
    (h : RevisedCoreEndRotations μ) (j : Site W 2) (b : Fin 2) :
    ENNReal.ofReal (Real.sqrt W) *
      (∫⁻ Y, ENNReal.ofReal (Real.sqrt (∑ k : Fin W, ‖Y j (b,k)‖^2)) ∂μ) ≤
      ENNReal.ofReal 8 * ∑ i : Fin W, ∫⁻ Y, ENNReal.ofReal ‖Y j (b,i)‖ ∂μ := by
  let X (k : Fin W) (Y : BandMatrix W 2) := Y j (b,k)
  have hm (k : Fin W) : Measurable (X k) := measurable_id.eval_matrix
  have hs (i : Fin W) := revisedCore_sign_expectation μ X hm
    (fun σ ↦ (revisedCore_sign_rotation hW μ h j b i σ).le)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hs i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum] at hsum
  have hsq : (W:ℝ≥0∞) = ENNReal.ofReal (Real.sqrt W) * ENNReal.ofReal (Real.sqrt W) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← sq,Real.sq_sqrt (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  rw [hsq,mul_assoc,mul_left_comm (ENNReal.ofReal 8)] at hsum
  exact (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal (Real.sqrt W) ≠ 0)
    ENNReal.ofReal_ne_top).mp hsum

theorem revisedCore_row_spread (hW : 0 < W) (μ : Measure (BandMatrix W 2))
    (h : RevisedCoreEndRotations μ) (j : Site W 2) :
    ENNReal.ofReal (Real.sqrt W) *
      (∫⁻ Y, ENNReal.ofReal (Real.sqrt (∑ k, ‖Y j k‖^2)) ∂μ) ≤
      ENNReal.ofReal 8 * ∑ i, ∫⁻ Y, ENNReal.ofReal ‖Y j i‖ ∂μ := by
  let F (b : Fin 2) (Y : BandMatrix W 2) := Real.sqrt (∑ i : Fin W, ‖Y j (b,i)‖^2)
  have hm b : Measurable (fun Y ↦ ENNReal.ofReal (F b Y)) := by
    unfold F
    exact (Finset.measurable_fun_sum _ (fun i _ ↦
      ((measurable_id.eval_matrix (i:=j) (j:=(b,i))).norm.pow_const 2))).sqrt.ennreal_ofReal
  have hp (Y : BandMatrix W 2) :
      ENNReal.ofReal (Real.sqrt (∑ k, ‖Y j k‖^2)) ≤ ∑ b, ENNReal.ofReal (F b Y) := by
    rw [Fintype.sum_prod_type,← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦
      show 0 ≤ F b Y from Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold F
    simp_rw [Real.sqrt_eq_rpow]
    exact real_finset_sum_rpow_le _ _ (fun _ _ ↦ by positivity) (by norm_num) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (lintegral_mono hp) zero_le).trans ?_
  rw [lintegral_finsetSum _ (fun b _ ↦ hm b),Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ ↦ revisedCore_block_spread hW μ h j b

end NHBandPoisson
