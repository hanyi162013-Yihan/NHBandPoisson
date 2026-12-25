module

public import NHBandPoisson.SchurFlagComplementGaussian

/-! Gram matrices of the actual Gaussian regression channels, with the band variance scaling. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder BigOperators

namespace NHBandPoisson

variable {k m : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
local notation "R" => Fin k ⊕ Fin m
local notation "U" => Matrix R (Fin m) ℂ
local notation "V" => Matrix R (Fin k) ℂ
local notation "H" => Matrix R R ℂ

omit [Fintype J] in
theorem schurFlagBlockProjection_isHermitian (b : R → J) (i : J) :
    (schurFlagBlockProjection b i).IsHermitian := by
  unfold schurFlagBlockProjection
  rw [Matrix.isHermitian_diagonal_iff]
  intro r
  split_ifs <;> simp [IsSelfAdjoint]

omit [Fintype J] in
theorem schurFlagBlockProjection_mul_self (b : R → J) (i : J) :
    schurFlagBlockProjection b i * schurFlagBlockProjection b i = schurFlagBlockProjection b i := by
  simp only [schurFlagBlockProjection,Matrix.diagonal_mul_diagonal]
  congr 1
  funext r
  split_ifs <;> simp

theorem flagRowResidualCovariance_mul_self (P : H) (Q : V) (hP : P*P=P)
    (hG : (flagConstraintCovariance P Q).PosDef) :
    flagRowResidualCovariance P Q * flagRowResidualCovariance P Q =
      flagRowResidualCovariance P Q := by
  let K := flagRowResidualCovariance P Q
  let G := flagConstraintCovariance P Q
  have hKP : K*P = K := by
    unfold K flagRowResidualCovariance
    simp only [Matrix.sub_mul,Matrix.mul_assoc,hP]
  have hKQ : K*Q = 0 := flagRowResidualCovariance_mul_frame P Q hG
  change K*K = K
  conv_lhs => arg 2; rw [show K = P - P*Q*G⁻¹*Qᴴ*P from rfl]
  rw [Matrix.mul_sub,hKP,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc K P,hKP,← Matrix.mul_assoc K Q,hKQ]
  simp

theorem flagConstraintCovariance_smul (t : ℂ) (P : H) (Q : V) :
    flagConstraintCovariance (t • P) Q = t • flagConstraintCovariance P Q := by
  simp only [flagConstraintCovariance,Matrix.smul_mul,Matrix.mul_smul]

theorem flagConstraintCovariance_inv_oneThird (P : H) (Q : V)
    (hG : (flagConstraintCovariance P Q).PosDef) :
    (flagConstraintCovariance ((1/3 : ℂ) • P) Q)⁻¹ = (3 : ℂ) • (flagConstraintCovariance P Q)⁻¹ := by
  let a : ℂˣ := Units.mk0 (1/3 : ℂ) (by norm_num)
  have ha : (↑a⁻¹ : ℂ) = 3 := by unfold a; norm_num
  rw [flagConstraintCovariance_smul]
  change (a • flagConstraintCovariance P Q)⁻¹ = _
  rw [Matrix.inv_smul' _ a ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)]
  change (↑a⁻¹ : ℂ) • (flagConstraintCovariance P Q)⁻¹ = _
  rw [ha]

theorem flagRowResidualCovariance_oneThird (P : H) (Q : V)
    (hG : (flagConstraintCovariance P Q).PosDef) :
    flagRowResidualCovariance ((1/3 : ℂ) • P) Q = (1/3 : ℂ) • flagRowResidualCovariance P Q := by
  unfold flagRowResidualCovariance
  rw [flagConstraintCovariance_inv_oneThird P Q hG]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_smul]
  norm_num

private theorem ginibreDualityGram_col {I : Type*} [Fintype I] (M : Matrix (Fin m) I ℂ) :
    ginibreDualityGram M.col = M * Mᴴ := by
  ext a b
  simp only [ginibreDualityGram,Matrix.sum_apply,Matrix.mul_apply,Matrix.vecMulVec_apply,
    Matrix.col_apply,Matrix.conjTranspose_apply,Complex.star_def]

private theorem ginibreDualityGram_conjRow {I : Type*} [Fintype I] (M : Matrix I (Fin m) ℂ) :
    ginibreDualityGram (fun r a ↦ conj (M r a)) = Mᴴ * M := by
  ext a b
  simp only [ginibreDualityGram,Matrix.sum_apply,Matrix.mul_apply,Matrix.vecMulVec_apply,
    Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_conj]

omit [Fintype J] in
theorem ginibreDualityGram_schurFlagLeftNoiseChannel (b : R → J) (U₀ : U) (i : J) :
    ginibreDualityGram (schurFlagLeftNoiseChannel b U₀ i) =
      U₀ᴴ * schurFlagBlockProjection b i * U₀ := by
  unfold schurFlagLeftNoiseChannel
  rw [ginibreDualityGram_col,Matrix.conjTranspose_mul,
    (schurFlagBlockProjection_isHermitian b i).eq,Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc U₀ᴴ,schurFlagBlockProjection_mul_self]

omit [Fintype J] [DecidableEq J] in
theorem ginibreDualityGram_schurFlagRightNoiseChannel (P : J → H) (Q : V) (U₀ : U)
    (i : J) (c : ℝ) (hc : c*c=1/3)
    (hP : (P i).PosSemidef) (hPP : P i * P i = P i)
    (hG : (flagConstraintCovariance (P i) Q).PosDef) :
    ginibreDualityGram (schurFlagRightNoiseChannel P Q U₀ c i) =
      flagComplementCovariance ((1/3 : ℂ) • P i) Q U₀ := by
  let K := flagRowResidualCovariance (P i) Q
  have hK : K.IsHermitian := (flagRowResidualCovariance_posSemidef (P i) Q hP hG).isHermitian
  have hKK : K*K = K := flagRowResidualCovariance_mul_self (P i) Q hPP hG
  have hc' : (c:ℂ)*(c:ℂ) = 1/3 := by
    rw [← Complex.ofReal_mul,hc,Complex.ofReal_div]
    norm_num
  change ginibreDualityGram (fun r a ↦ conj (((c : ℂ) • (K*U₀)) r a)) = _
  rw [ginibreDualityGram_conjRow,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
    hK.eq,show star (c : ℂ) = (c : ℂ) from Complex.conj_ofReal c,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,hc']
  unfold flagComplementCovariance
  rw [flagRowResidualCovariance_oneThird (P i) Q hG, Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  change U₀ᴴ * K * (K * U₀) = U₀ᴴ * K * U₀
  rw [Matrix.mul_assoc U₀ᴴ K (K*U₀),← Matrix.mul_assoc K K U₀,hKK,← Matrix.mul_assoc]

end NHBandPoisson
