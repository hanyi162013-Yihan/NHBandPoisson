module

public import PeriodicBands.ComplexColumnSelection
public import PeriodicBands.FairSignSampling

/-! # Bounded complex pair increments form a contraction with retained column mass -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def maskedPairCoefficient {ι : Type*} (σ : ι → Bool) (x y : ι → ℂ) (M : ℝ) (j : ι) : ℂ :=
  if σ j then (x j - y j) / (2 * (M : ℂ)) else 0

def maskedPairCenter {ι : Type*} (σ : ι → Bool) (x y : ι → ℂ) (j : ι) : ℂ :=
  if σ j then (x j + y j) / 2 else x j

def maskedPairValue {ι : Type*} (σ : ι → Bool) (x y : ι → ℂ) (ε : ι → Bool) (j : ι) : ℂ :=
  if σ j then (if ε j then x j else y j) else x j

theorem masked_pair_coefficient_norm_le_one {ι : Type*} (σ : ι → Bool) (x y : ι → ℂ)
    {M : ℝ} (hM : 0 < M) (hUpper : ∀ j, σ j = true → ‖x j - y j‖ ≤ M) (j : ι) :
    ‖maskedPairCoefficient σ x y M j‖ ≤ 1 := by
  by_cases hj : σ j = true
  · simp only [maskedPairCoefficient, hj, ite_true, norm_div, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mpr
    have := hUpper j hj
    linarith
  · simp [maskedPairCoefficient, hj]

theorem masked_pair_weighted_matrix_norm {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1)
    (σ : ι → Bool) (x y : ι → ℂ) {M : ℝ} (hM : 0 < M)
    (hUpper : ∀ j, σ j = true → ‖x j - y j‖ ≤ M) :
    ‖T * Matrix.diagonal (maskedPairCoefficient σ x y M)‖ ≤ 1 := by
  have hDiag : ‖Matrix.diagonal (maskedPairCoefficient σ x y M)‖ ≤ (1 : ℝ) := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (masked_pair_coefficient_norm_le_one σ x y hM hUpper)
  exact (Matrix.l2_opNorm_mul _ _).trans (by nlinarith [norm_nonneg T, norm_nonneg (Matrix.diagonal (maskedPairCoefficient σ x y M))])

theorem masked_pair_weighted_energy_lower {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] (T : Matrix κ ι ℂ) (σ : ι → Bool) (x y : ι → ℂ)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hLower : ∀ j, σ j = true → δ ≤ ‖x j - y j‖) :
    (δ / (2 * M)) ^ 2 * (∑ i, ∑ j, ‖complexSelectedColumns T σ i j‖ ^ 2) ≤
      ∑ i, ∑ j, ‖(T * Matrix.diagonal (maskedPairCoefficient σ x y M)) i j‖ ^ 2 := by
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : σ j = true
  · rw [Matrix.mul_diagonal]
    simp only [complexSelectedColumns, maskedPairCoefficient, hj, ite_true, norm_mul, norm_div,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, mul_pow]
    have hDiv := div_le_div_of_nonneg_right (hLower j hj) (by positivity : (0 : ℝ) ≤ 2 * M)
    have hSq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ δ / (2 * M)) hDiv 2
    nlinarith [mul_le_mul_of_nonneg_left hSq (sq_nonneg ‖T i j‖)]
  · simp [complexSelectedColumns, maskedPairCoefficient, hj, Matrix.mul_diagonal]

theorem masked_pair_value_affine {ι : Type*} (σ : ι → Bool) (x y : ι → ℂ)
    (ε : ι → Bool) {M : ℝ} (hM : M ≠ 0) (j : ι) :
    maskedPairValue σ x y ε j = maskedPairCenter σ x y j +
      (M : ℂ) * maskedPairCoefficient σ x y M j * (fairBitSign (ε j) : ℂ) := by
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  cases hs : σ j <;> cases he : ε j <;>
    simp [maskedPairValue, maskedPairCenter, maskedPairCoefficient, fairBitSign, hs, he]
    <;> field_simp <;> ring

theorem masked_pair_image_affine {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix κ ι ℂ) (σ : ι → Bool) (x y : ι → ℂ) (ε : ι → Bool) (b : κ → ℂ)
    {M : ℝ} (hM : M ≠ 0) (i : κ) :
    (T *ᵥ maskedPairValue σ x y ε) i + b i = (M : ℂ) *
      (((T * Matrix.diagonal (maskedPairCoefficient σ x y M)) *ᵥ (fun j => (fairBitSign (ε j) : ℂ))) i +
        ((T *ᵥ maskedPairCenter σ x y) i + b i) / (M : ℂ)) := by
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, masked_pair_value_affine σ x y ε hM,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  field_simp
  have hCom (a b c : ℂ) : a * (M : ℂ) * b * c = (M : ℂ) * a * b * c := by ring
  simp_rw [hCom]
  ring

end PeriodicBands
