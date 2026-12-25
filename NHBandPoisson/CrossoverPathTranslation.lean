module

public import NHBandPoisson.CrossoverPathFunctional

/-! Translating all spectral points leaves the continuum coefficient
and the source exponent unchanged. This is the translation invariance
in the fixed-time correlation formula. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Kronecker

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "G" => ComplexUnitary (Fin k)

theorem crossoverTensorSource_translate (D A : M) (c : ℂ) :
    crossoverTensorSource (D+c • (1:M)) (A+c • (1:M))=crossoverTensorSource D A := by
  simp only [crossoverTensorSource,Matrix.kronecker_add,Matrix.add_kronecker,Matrix.kronecker_smul,
    Matrix.smul_kronecker]
  abel

theorem crossoverPathCoefficient_translate (τ : ℝ) (D A F : M) (U : G) (c : ℂ) :
    crossoverPathCoefficient τ (D+c • (1:M)) (A+c • (1:M)) F U=
      crossoverPathCoefficient τ D A F U := by
  unfold crossoverPathCoefficient
  rw [crossoverTensorSource_translate]

private theorem crossover_conjugated_trace_translate (B S R : M)
    (hSR : S*R=1) (hRS : R*S=1) (c : ℂ) :
    ((B+c • (1:M))ᴴ*(S*(B+c • (1:M))*R)).trace=
      (Bᴴ*(S*B*R)).trace+c*star B.trace+star c*B.trace+star c*c*(k:ℂ) := by
  have hConj : S*(B+c • (1:M))*R=S*B*R+c • (1:M) := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hSR]
  have hTrace : (S*B*R).trace=B.trace := by
    rw [Matrix.trace_mul_comm _ R,← Matrix.mul_assoc R S B,hRS,Matrix.one_mul]
  rw [hConj]
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_conjTranspose,Matrix.trace_one,
    Fintype.card_fin,smul_eq_mul,hTrace]
  ring

theorem crossoverPathSourceExponent_translate (D A : M) (hTrace : A.trace=D.trace)
    (F : ℝ → M) (U : ℝ → G) (hF : ∀ s∈Icc (0:ℝ) 1, IsUnit (F s).det) (c : ℂ) :
    crossoverPathSourceExponent (D+c • (1:M)) (A+c • (1:M)) F U=
      crossoverPathSourceExponent D A F U := by
  unfold crossoverPathSourceExponent
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  dsimp only
  have hU₁ : (U s).valᴴ*(U s).val=1 := Unitary.star_mul_self_of_mem (U s).property
  have hU₂ : (U s).val*(U s).valᴴ=1 := Unitary.mul_star_self_of_mem (U s).property
  have hF₁ : F s*(F s)⁻¹=1 := Matrix.mul_nonsing_inv _ (hF s hs)
  have hF₂ : (F s)⁻¹*F s=1 := Matrix.nonsing_inv_mul _ (hF s hs)
  rw [Matrix.trace_mul_comm ((U s).valᴴ*(D+c • (1:M))*(U s).val) _,
    crossover_conjugated_trace_translate D (U s).valᴴ (U s).val hU₁ hU₂,
    Matrix.mul_assoc (A+c • (1:M))ᴴ (F s) (A+c • (1:M)),
    Matrix.mul_assoc (A+c • (1:M))ᴴ (F s*(A+c • (1:M))) (F s)⁻¹,
    crossover_conjugated_trace_translate A (F s) (F s)⁻¹ hF₁ hF₂,
    hTrace,Matrix.trace_mul_comm ((U s).valᴴ*D*(U s).val) _,
    Matrix.mul_assoc Aᴴ (F s) A,Matrix.mul_assoc Aᴴ (F s*A) (F s)⁻¹]
  ring

theorem crossoverPathSignedWeight_translate (D A : M) (hTrace : A.trace=D.trace)
    (F : ℝ → M) (U : ℝ → G) (hF : ∀ s∈Icc (0:ℝ) 1, IsUnit (F s).det)
    (m : ℤ) (Φ : ℝ → Matrix ((Fin k×Fin k) ⊕ (Fin k×Fin k))
      ((Fin k×Fin k) ⊕ (Fin k×Fin k)) ℂ) (c : ℂ) :
    crossoverPathSignedWeight (D+c • (1:M)) (A+c • (1:M)) F U m Φ=
      crossoverPathSignedWeight D A F U m Φ := by
  unfold crossoverPathSignedWeight
  rw [crossoverPathSourceExponent_translate D A hTrace F U hF c]

end NHBandPoisson
