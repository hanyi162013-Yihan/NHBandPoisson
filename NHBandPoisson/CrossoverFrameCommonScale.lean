module

public import NHBandPoisson.CrossoverFrameNormalization

/-! A constant positive scale in the cone path cancels against its
mean normalization, so it has no effect on the mixed path functional. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem crossoverMatrixPathIntegral_real_smul {k : ℕ} (P : ℝ→M[k]) (c : ℝ) :
    crossoverMatrixPathIntegral (fun s ↦ c • P s)=c • crossoverMatrixPathIntegral P := by
  ext i j
  change (∫ s in (0:ℝ)..1,c • P s i j)=c • (∫ s in (0:ℝ)..1,P s i j)
  exact intervalIntegral.integral_smul c _

private theorem crossoverMatrixSqrt_square_smul {k : ℕ} {c : ℝ} (hc : 0≤c)
    (A : M[k]) (hA : A.PosSemidef) :
    CFC.sqrt (c^2 • A)=c • CFC.sqrt A := by
  apply CFC.sqrt_unique _ (smul_nonneg hc (CFC.sqrt_nonneg A))
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,CFC.sqrt_mul_sqrt_self A hA.nonneg,pow_two]

theorem crossoverMeanNormalizedFrame_commonScale {k : ℕ} (P : ℝ→M[k]) {c : ℝ}
    (hc : 0<c) (hP : (crossoverMatrixPathIntegral P).PosDef) :
    crossoverMeanNormalizedFrame (fun s ↦ c^2 • P s)=crossoverMeanNormalizedFrame P := by
  let K := crossoverMatrixPathIntegral P
  let S := CFC.sqrt K
  have hSq : S*S=K := CFC.sqrt_mul_sqrt_self K hP.posSemidef.nonneg
  have hK : IsUnit K := hP.isUnit
  have hS : IsUnit S := isUnit_of_mul_isUnit_left (hSq.symm ▸ hK)
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hC : (c:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hInv : ((c:ℂ) • S)⁻¹=(c:ℂ)⁻¹ • S⁻¹ := by
    letI := invertibleOfNonzero hC
    rw [Matrix.inv_smul _ _ hd,invOf_eq_inv]
  funext s
  unfold crossoverMeanNormalizedFrame
  rw [crossoverMatrixPathIntegral_real_smul,crossoverMatrixSqrt_square_smul hc.le _ hP.posSemidef]
  change ((c:ℂ) • S)⁻¹*((((c^2:ℝ):ℂ)) • P s)*((c:ℂ) • S)⁻¹=S⁻¹*P s*S⁻¹
  have he : (c:ℂ)⁻¹*(((c:ℂ)^2)*(c:ℂ)⁻¹)=1 := by field_simp
  simp only [hInv,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_pow,he,one_smul]

theorem crossoverPathSourceExponent_smul {k : ℕ} (D A : M[k]) (F : ℝ→M[k])
    (U : ℝ→ComplexUnitary (Fin k)) (c : ℝ→ℂ)
    (hc : ∀ s∈Icc (0:ℝ) 1,c s≠0) (hF : ∀ s∈Icc (0:ℝ) 1,IsUnit (F s).det) :
    crossoverPathSourceExponent D A (fun s ↦ c s • F s) U=crossoverPathSourceExponent D A F U := by
  unfold crossoverPathSourceExponent
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  have hInv : (c s • F s)⁻¹=(c s)⁻¹ • (F s)⁻¹ := by
    letI := invertibleOfNonzero (hc s hs)
    rw [Matrix.inv_smul _ _ (hF s hs),invOf_eq_inv]
  dsimp only
  simp only [hInv,Matrix.mul_smul,Matrix.smul_mul,smul_smul,inv_mul_cancel₀ (hc s hs),one_smul]

end NHBandPoisson
