module

public import PeriodicBands.OffSquareDecomposition
public import PeriodicBands.OriginalRectangularNoise

/-! # Exact physical variance rescaling and the fresh-square determinant -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def freshVarianceRatio (w m : ℕ) : ℝ := Real.sqrt ((m : ℝ) / w)

theorem freshVarianceRatio_pos {w m : ℕ} (hw : 0 < w) (hm : 0 < m) : 0 < freshVarianceRatio w m :=
  Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hm) (by exact_mod_cast hw))

theorem fresh_variance_reciprocal_identity {w m : ℕ} (hw : 0 < w) (hm : 0 < m) :
    freshVarianceRatio w m * Real.sqrt ((w : ℝ) / m) = 1 := by
  have hwNe : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have hmNe : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [freshVarianceRatio, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg w))]
  have hRatio : ((m : ℝ) / w) * ((w : ℝ) / m) = 1 := by field_simp
  rw [hRatio, Real.sqrt_one]

theorem original_noise_tested_variance_rescaling {w m : ℕ} (hw : 0 < w) (hm : 0 < m)
    (θ x : Fin m → Fin w → ℝ) (c : Fin m ↪o Fin w) :
    (originalRectangularNoise θ x).submatrix id c =
      (freshVarianceRatio w m : ℂ) • originalRectangularNoise (fun i j => θ i (c j)) (fun i j => x i (c j)) := by
  have hwRoot : (Real.sqrt (w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hw : (0 : ℝ) < w)).ne'
  have hmRoot : (Real.sqrt (m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hm : (0 : ℝ) < m)).ne'
  ext i j
  change (((θ i (c j) * x i (c j) / Real.sqrt w : ℝ) : ℂ)) =
    (freshVarianceRatio w m : ℂ) * ((θ i (c j) * x i (c j) / Real.sqrt m : ℝ) : ℂ)
  rw [freshVarianceRatio, Real.sqrt_div (Nat.cast_nonneg m)]
  push_cast
  field_simp [hwRoot, hmRoot]
  <;> ring

theorem normalized_fresh_square_factorization {m : ℕ} (Z F B : Matrix (Fin m) (Fin m) ℂ)
    (hB : IsUnit B) {κ s : ℂ} (hκs : κ * s = 1) :
    F + (κ • Z) * B = (κ • (Z + (s • F) * B⁻¹)) * B := by
  have hUnit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hInverse : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hUnit
  have hNormalize : (κ • ((s • F) * B⁻¹)) * B = F := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, hInverse, Matrix.mul_one, smul_smul, hκs, one_smul]
  rw [smul_add, Matrix.add_mul, hNormalize]
  abel

theorem normalized_fresh_square_determinant_norm {m : ℕ} (Z F B : Matrix (Fin m) (Fin m) ℂ)
    (hB : IsUnit B) {κ s : ℝ} (hκ : 0 < κ) (hκs : κ * s = 1) :
    ‖(F + ((κ : ℂ) • Z) * B).det‖ =
      κ ^ m * ‖(Z + ((s : ℂ) • F) * B⁻¹).det‖ * ‖B.det‖ := by
  have hComplex : (κ : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hκs
  rw [normalized_fresh_square_factorization Z F B hB hComplex, Matrix.det_mul, Matrix.det_smul,
    norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ, Fintype.card_fin]

end PeriodicBands
