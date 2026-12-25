module

public import NHBandPoisson.ComplexGramDeterminantLaplace
public import NHBandPoisson.RealifiedComplexCovarianceSupport

/-! The determinant of the complex positive Gram tilt is positive real. -/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 2100000 in
theorem exists_pos_real_det_one_add_diagonal_mul_of_posSemidef
    {G : Matrix I I ℂ} (hG : G.PosSemidef) (s : I → ℝ≥0) :
    ∃ r : ℝ, 0 < r ∧ (1 + Matrix.diagonal (fun j ↦ ((s j : ℝ) : ℂ)) * G).det = (r : ℂ) := by
  let D := Matrix.diagonal (fun j ↦ ((s j : ℝ) : ℂ))
  let B := Matrix.diagonal (fun j ↦ ((Real.sqrt (s j : ℝ)) : ℂ))
  have hD : B * B = D := by
    unfold B D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (s j).coe_nonneg]
  have hB : Bᴴ = B := by
    unfold B
    simp [Matrix.diagonal_conjTranspose]
  have hTilt : (B * G * B).PosSemidef := by
    have h := hG.conjTranspose_mul_mul_same B
    rwa [hB] at h
  have hPos : (1 + B * G * B : Matrix I I ℂ).PosDef :=
    Matrix.PosDef.one.add_posSemidef hTilt
  have hDet : (1 + D * G).det = (1 + B * G * B).det := by
    calc
      _ = (1 + B * (B * G)).det := by rw [← hD, Matrix.mul_assoc]
      _ = _ := Matrix.det_one_add_mul_comm B (B * G)
  let r := ∏ j, hPos.isHermitian.eigenvalues j
  refine ⟨r, Finset.prod_pos fun j _ ↦ hPos.eigenvalues_pos j, ?_⟩
  change (1 + D * G).det = (r : ℂ)
  rw [hDet, hPos.isHermitian.det_eq_prod_eigenvalues]
  simp [r]

theorem norm_det_one_add_diagonal_mul_of_posSemidef
    {G : Matrix I I ℂ} (hG : G.PosSemidef) (s : I → ℝ≥0) :
    ‖(1 + Matrix.diagonal (fun j ↦ ((s j : ℝ) : ℂ)) * G).det‖ =
      (1 + Matrix.diagonal (fun j ↦ ((s j : ℝ) : ℂ)) * G).det.re := by
  obtain ⟨r, hr, h⟩ := exists_pos_real_det_one_add_diagonal_mul_of_posSemidef hG s
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.ofReal_re]

theorem squaredComplexGaussianLaplaceFactor_eq_reconstructedGram_det
    (K : GaussianCovarianceCone (I × Fin 2)) (s : I → ℝ≥0) (hK : K ∈ realifiedComplexCovariances I) :
    squaredComplexGaussianLaplaceFactor K s =
      ((1 + Matrix.diagonal (fun j ↦ ((s j : ℝ) : ℂ)) * complexGramFromRealCovariance K).det.re)⁻¹ := by
  rw [squaredComplexGaussianLaplaceFactor_eq_complex_det_of_realification K _ s hK.1,
    norm_det_one_add_diagonal_mul_of_posSemidef hK.2]

end NHBandPoisson
