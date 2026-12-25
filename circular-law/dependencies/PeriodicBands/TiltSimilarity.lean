module

public import PeriodicBands.TiltedBandProfiles
public import PeriodicBands.TiltNormalizerGap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # The exact diagonal tilt conjugation on the original matrix

This proves characteristic-polynomial preservation, the winding-factor entry
formula, and exact homogenization of every nonwrapping band label. Rotating a
selected deep cut and bounding the total remainder are subsequent steps.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

def tiltedRealBandMatrix (n W : ℕ) (ξ : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Real.sqrt (tiltedBandProfile n W i j) * ξ i j

def uniformRealBandMatrix (n W : ℕ) (ξ : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := by
  classical
  exact fun i j => if OnCompleteBand n W i j then ξ i j / Real.sqrt (2 * W + 1) else 0

def tiltDiagonal (n W : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (fun i => Real.exp (2 * (i.val : ℝ) / W))

def tiltDiagonalInverse (n W : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (fun i => Real.exp (-(2 * (i.val : ℝ) / W)))

theorem tiltDiagonal_mul_inverse (n W : ℕ) : tiltDiagonal n W * tiltDiagonalInverse n W = 1 := by
  simp [tiltDiagonal, tiltDiagonalInverse, Matrix.diagonal_mul_diagonal, ← Real.exp_add]

theorem tiltDiagonal_inverse_mul (n W : ℕ) : tiltDiagonalInverse n W * tiltDiagonal n W = 1 := by
  simp [tiltDiagonal, tiltDiagonalInverse, Matrix.diagonal_mul_diagonal, ← Real.exp_add]

def tiltConjugate {n : ℕ} (W : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  tiltDiagonal n W * X * tiltDiagonalInverse n W

theorem tiltConjugate_charpoly {n : ℕ} (W : ℕ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : (tiltConjugate W X).charpoly = X.charpoly := by
  rw [tiltConjugate, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, tiltDiagonal_inverse_mul, Matrix.one_mul]

theorem tiltedBandWeight_sqrt (W : ℕ) (k : BandStep W) :
    Real.sqrt (tiltedBandWeight W k) =
      Real.exp (2 * signedStep W k / W) / Real.sqrt (tiltedBandNormalizer W) := by
  have hExp : Real.exp (4 * signedStep W k / W) = (Real.exp (2 * signedStep W k / W)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [tiltedBandWeight, Real.sqrt_div (Real.exp_pos _).le, hExp, Real.sqrt_sq (Real.exp_pos _).le]

theorem tiltConjugate_band_entry {n W : ℕ} (hSize : 2 * W + 1 ≤ n + 1)
    (ξ : Fin (n + 1) → Fin (n + 1) → ℝ) (i j : Fin (n + 1))
    (k : BandStep W) (hj : j = i + stepOffset n W k) :
    tiltConjugate W (tiltedRealBandMatrix n W ξ) i j =
      ξ i j / Real.sqrt (tiltedBandNormalizer W) *
        Real.exp (2 * ((i.val : ℝ) - j.val + signedStep W k) / W) := by
  have hExp : Real.exp (2 * (i.val : ℝ) / W) * Real.exp (2 * signedStep W k / W) *
      Real.exp (-(2 * (j.val : ℝ) / W)) =
      Real.exp (2 * ((i.val : ℝ) - j.val + signedStep W k) / W) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [tiltConjugate, tiltDiagonal, tiltDiagonalInverse, Matrix.diagonal_mul,
    Matrix.mul_diagonal, tiltedRealBandMatrix, tiltedBandProfile_entry hSize i j k hj,
    tiltedBandWeight_sqrt]
  calc
    _ = ξ i j / Real.sqrt (tiltedBandNormalizer W) *
        (Real.exp (2 * (i.val : ℝ) / W) * Real.exp (2 * signedStep W k / W) *
          Real.exp (-(2 * (j.val : ℝ) / W))) := by ring
    _ = _ := by rw [hExp]

def tiltAmplitude (W : ℕ) : ℝ := Real.sqrt (2 * W + 1) / Real.sqrt (tiltedBandNormalizer W)

theorem tiltAmplitude_pos (W : ℕ) : 0 < tiltAmplitude W := by
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (tiltedBandNormalizer_pos W))

theorem tiltAmplitude_sq (W : ℕ) : tiltAmplitude W ^ 2 = tiltEnergyRatio W := by
  simp [tiltAmplitude, tiltEnergyRatio, div_pow, Real.sq_sqrt (tiltedBandNormalizer_pos W).le,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 * W + 1 by positivity)]

theorem tiltAmplitude_uniform_energy_gap {W : ℕ} (hW : 0 < W) : tiltAmplitude W ^ 2 ≤ 3 / 11 := by
  rw [tiltAmplitude_sq]
  exact (tiltEnergyRatio_uniform_gap hW).2.1

theorem scaled_uniform_band_entry {n W : ℕ} (ξ : Fin (n + 1) → Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) (hBand : OnCompleteBand n W i j) :
    (tiltAmplitude W • uniformRealBandMatrix n W ξ) i j = ξ i j / Real.sqrt (tiltedBandNormalizer W) := by
  simp only [Matrix.smul_apply, smul_eq_mul, uniformRealBandMatrix, if_pos hBand, tiltAmplitude]
  have hb : Real.sqrt (2 * W + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

def tiltRemainder (n W : ℕ) (ξ : Fin (n + 1) → Fin (n + 1) → ℝ) :=
  tiltConjugate W (tiltedRealBandMatrix n W ξ) - tiltAmplitude W • uniformRealBandMatrix n W ξ

theorem tiltRemainder_band_entry {n W : ℕ} (hSize : 2 * W + 1 ≤ n + 1)
    (ξ : Fin (n + 1) → Fin (n + 1) → ℝ) (i j : Fin (n + 1))
    (k : BandStep W) (hj : j = i + stepOffset n W k) :
    tiltRemainder n W ξ i j = ξ i j / Real.sqrt (tiltedBandNormalizer W) *
      (Real.exp (2 * ((i.val : ℝ) - j.val + signedStep W k) / W) - 1) := by
  rw [tiltRemainder, Matrix.sub_apply, tiltConjugate_band_entry hSize ξ i j k hj,
    scaled_uniform_band_entry ξ i j ⟨k, hj⟩]
  ring

theorem tiltRemainder_nonwrapping_zero {n W : ℕ} (hSize : 2 * W + 1 ≤ n + 1)
    (ξ : Fin (n + 1) → Fin (n + 1) → ℝ) (i j : Fin (n + 1))
    (k : BandStep W) (hj : j = i + stepOffset n W k)
    (hNonwrap : signedStep W k = (j.val : ℝ) - i.val) : tiltRemainder n W ξ i j = 0 := by
  rw [tiltRemainder_band_entry hSize ξ i j k hj, hNonwrap]
  have hZero : (i.val : ℝ) - j.val + ((j.val : ℝ) - i.val) = 0 := by ring
  simp [hZero]

theorem tiltRemainder_off_band_zero {n W : ℕ} (ξ : Fin (n + 1) → Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) (hBand : ¬ OnCompleteBand n W i j) : tiltRemainder n W ξ i j = 0 := by
  simp [tiltRemainder, tiltConjugate, tiltDiagonal, tiltDiagonalInverse,
    Matrix.diagonal_mul, Matrix.mul_diagonal, tiltedRealBandMatrix,
    tiltedBandProfile_off_band n W i j hBand, uniformRealBandMatrix, hBand]

theorem original_tilt_characteristic_identity (n W : ℕ)
    (ξ : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (tiltAmplitude W • uniformRealBandMatrix n W ξ + tiltRemainder n W ξ).charpoly =
      (tiltedRealBandMatrix n W ξ).charpoly := by
  have hEq : tiltAmplitude W • uniformRealBandMatrix n W ξ + tiltRemainder n W ξ =
      tiltConjugate W (tiltedRealBandMatrix n W ξ) := by
    simp only [tiltRemainder]
    abel
  rw [hEq, tiltConjugate_charpoly]

end PeriodicBands
