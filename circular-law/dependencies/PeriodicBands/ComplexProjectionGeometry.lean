module

public import PeriodicBands.ComplexRealGram

/-! # Contraction and shift budgets for a complex matrix on real inputs -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem complex_contraction_image_energy_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1) (x : ι → ℂ) :
    (∑ i, ‖(T *ᵥ x) i‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2 := by
  have hVec := T.l2_opNorm_mulVec (WithLp.toLp 2 x)
  have hNorm : ‖WithLp.toLp 2 (T *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
    calc
      _ ≤ ‖T‖ * ‖WithLp.toLp 2 x‖ := hVec
      _ ≤ 1 * ‖WithLp.toLp 2 x‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ = _ := one_mul _
  simpa only [EuclideanSpace.norm_sq_eq] using pow_le_pow_left₀ (norm_nonneg _) hNorm 2

theorem complexRealGram_cap_of_norm_le_one {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1) :
    (1 - complexRealGram T).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.sub (complexRealGram_posSemidef T).isHermitian) ?_
  intro x
  have hEnergy := complex_contraction_image_energy_le T hT (fun j => (x j : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hEnergy
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  rw [complexRealGram_energy]
  simpa only [dotProduct, ← pow_two] using sub_nonneg.mpr hEnergy

def complexProjectionShiftCoefficient {κ ι : Type*} [Fintype κ]
    (T : Matrix κ ι ℂ) (b : κ → ℂ) : ι → ℝ := fun j => ((T.conjTranspose *ᵥ b) j).re

theorem complex_projection_shift_coefficient_budget {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1) (b : κ → ℂ) :
    (∑ j, complexProjectionShiftCoefficient T b j ^ 2) ≤ ∑ i, ‖b i‖ ^ 2 := by
  have hAdj : ‖T.conjTranspose‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose T).trans_le hT
  apply le_trans _ (complex_contraction_image_energy_le T.conjTranspose hAdj b)
  apply Finset.sum_le_sum
  intro j _
  dsimp only [complexProjectionShiftCoefficient]
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (((T.conjTranspose *ᵥ b) j).im)]

theorem complexProjectionShiftCoefficient_parts {κ ι : Type*} [Fintype κ]
    (T : Matrix κ ι ℂ) (b : κ → ℂ) (j : ι) :
    complexProjectionShiftCoefficient T b j =
      ((complexRealPartMatrix T).transpose *ᵥ (fun i => (b i).re)) j +
        ((complexImagPartMatrix T).transpose *ᵥ (fun i => (b i).im)) j := by
  simp [complexProjectionShiftCoefficient, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, complexRealPartMatrix, complexImagPartMatrix,
    Complex.mul_re, Finset.sum_add_distrib]

theorem complex_projection_shift_cross_identity {κ ι : Type*} [Fintype κ] [Fintype ι]
    (T : Matrix κ ι ℂ) (b : κ → ℂ) (x : ι → ℝ) :
    (∑ i : κ, ((complexRealPartMatrix T *ᵥ x) i * (b i).re +
      (complexImagPartMatrix T *ᵥ x) i * (b i).im)) =
      ∑ j, complexProjectionShiftCoefficient T b j * x j := by
  simp only [complexProjectionShiftCoefficient_parts, add_mul, Finset.sum_add_distrib]
  change (complexRealPartMatrix T *ᵥ x) ⬝ᵥ (fun i => (b i).re) +
    (complexImagPartMatrix T *ᵥ x) ⬝ᵥ (fun i => (b i).im) = _
  rw [dotProduct_comm (complexRealPartMatrix T *ᵥ x),
    ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm x _,
    dotProduct_comm (complexImagPartMatrix T *ᵥ x),
    ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm x _]
  rfl

theorem complex_real_affine_energy_identity {κ ι : Type*} [Fintype κ] [Fintype ι]
    (T : Matrix κ ι ℂ) (b : κ → ℂ) (x : ι → ℝ) :
    (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) =
      x ⬝ᵥ (complexRealGram T *ᵥ x) +
        2 * (∑ j, complexProjectionShiftCoefficient T b j * x j) + ∑ i, ‖b i‖ ^ 2 := by
  have hTerm (i : κ) : ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2 =
      ‖(T *ᵥ (fun j => (x j : ℂ))) i‖ ^ 2 +
        2 * ((complexRealPartMatrix T *ᵥ x) i * (b i).re +
          (complexImagPartMatrix T *ᵥ x) i * (b i).im) + ‖b i‖ ^ 2 := by
    rw [complex_real_input_mulVec_parts]
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, ← complexRealGram_energy]
  have hCross := complex_projection_shift_cross_identity T b x
  rw [Finset.sum_add_distrib] at hCross
  rw [hCross]

end PeriodicBands
