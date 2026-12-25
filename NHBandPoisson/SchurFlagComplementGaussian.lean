module

public import NHBandPoisson.SchurFlagAmbientRegression
public import NHBandPoisson.GinibreFiniteGaussianDuality

/-! The conditional complementary matrix read in the rank-one channels of the finite Gaussian duality. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise NNReal BigOperators ComplexConjugate

namespace NHBandPoisson

variable {k m : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
local notation "R" => Fin k ⊕ Fin m
local notation "C" => Matrix R (Fin m) ℂ
local notation "V" => Matrix R (Fin k) ℂ
local notation "A" => Matrix (Fin k) (Fin k) ℂ

def schurFlagComplementColumns (U : ComplexUnitary R) : C :=
  U.val.submatrix id Sum.inr

theorem schurFlagComplementColumns_compress (U : ComplexUnitary R) (X : Matrix R R ℂ) :
    (U.valᴴ * X * U.val).toBlocks₂₂ =
      (schurFlagComplementColumns U)ᴴ * X * schurFlagComplementColumns U := rfl

def schurFlagBlockProjection (b : R → J) (i : J) : Matrix R R ℂ :=
  Matrix.diagonal (fun r ↦ if b r = i then 1 else 0)

def schurFlagBlockRegressionMean (b : R → J) (P : J → Matrix R R ℂ) (Q : V) (B : A) :
    Matrix R R ℂ :=
  ∑ i, schurFlagBlockProjection b i * (Q*B) *
    ((flagConstraintCovariance (P i) Q)⁻¹ * Qᴴ * P i)

def schurFlagLeftNoiseChannel (b : R → J) (U : C) (i : J) (r : R) : Fin m → ℂ :=
  (Uᴴ * schurFlagBlockProjection b i).col r

def schurFlagRightNoiseChannel (P : J → Matrix R R ℂ) (Q : V) (U : C)
    (c : ℝ) (i : J) (r : R) : Fin m → ℂ :=
  fun a ↦ conj ((c : ℂ) * (flagRowResidualCovariance (P i) Q * U) r a)

omit [DecidableEq J] in
private theorem ginibreDualitySpatialNoise_eq_sum_matrices
    {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (H : J → Matrix (Fin m) I₁ ℂ) (K : J → Matrix I₂ (Fin m) ℂ)
    (g : J × (I₁ × I₂) → ℂ) :
    ginibreDualitySpatialNoise (fun i r ↦ (H i).col r)
      (fun i r a ↦ conj (K i r a)) g =
      ∑ i : J, H i * (Matrix.of (fun r s ↦ g (i,(r,s)))) * K i := by
  ext a b
  simp only [ginibreDualitySpatialNoise,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply,Matrix.col_apply,Complex.conj_conj,Matrix.mul_apply,Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

omit [Fintype J] in
private theorem schurFlagBlockProjection_mul_apply
    {I : Type*} (b : R → J) (i : J) (M : Matrix R I ℂ) (r : R) (a : I) :
    (schurFlagBlockProjection b i * M) r a = if b r = i then M r a else 0 := by
  rw [schurFlagBlockProjection, Matrix.diagonal_mul]
  split_ifs <;> simp

theorem schurFlagSplitRowsMatrix_intrinsicRegression_block
    (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
    (q : SchurFlagSupportedPivots (k := k) S) (b : R → J) (P : J → Matrix R R ℂ)
    (hP : ∀ r, schurFlagRowSupportProjection S r = P (b r))
    (Q : V) (B : A) (c : ℝ) (g : J × (R × R) → ℂ) :
    schurFlagSplitRowsMatrix S q
      (schurFlagIntrinsicRegressionMap S q (Q,B) (schurFlagSplitAmbientNoise S q
        (schurFlagBandGaussianArray b c g))) =
      schurFlagBlockRegressionMean b P Q B +
        ∑ i, schurFlagBlockProjection b i *
          (Matrix.of (fun r s ↦ (c : ℂ) * g (i,(r,s))) *
            flagRowResidualCovariance (P i) Q) := by
  ext r a
  rw [congrFun (schurFlagSplitRowsMatrix_intrinsicRegression_ambient S q Q B _ r) a]
  simp only [hP,schurFlagBlockRegressionMean,Matrix.add_apply,Matrix.sum_apply,
    Matrix.mul_assoc (schurFlagBlockProjection b _) (Q*B),schurFlagBlockProjection_mul_apply,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Pi.add_apply,add_comm]
  rfl

theorem schurFlagComplement_intrinsicRegression_eq_rankOneNoise
    (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
    (q : SchurFlagSupportedPivots (k := k) S) (b : R → J) (P : J → Matrix R R ℂ)
    (hP : ∀ r, schurFlagRowSupportProjection S r = P (b r))
    (Q : V) (U : C) (B : A) (c : ℝ) (g : J × (R × R) → ℂ) :
    Uᴴ * schurFlagSplitRowsMatrix S q
      (schurFlagIntrinsicRegressionMap S q (Q,B) (schurFlagSplitAmbientNoise S q
        (schurFlagBandGaussianArray b c g))) * U =
      Uᴴ * schurFlagBlockRegressionMean b P Q B * U +
      ginibreDualitySpatialNoise (schurFlagLeftNoiseChannel b U)
        (schurFlagRightNoiseChannel P Q U c) g := by
  rw [schurFlagSplitRowsMatrix_intrinsicRegression_block S q b P hP Q B c g]
  have hs (i : J) : Matrix.of (fun r s ↦ (c : ℂ) * g (i,(r,s))) =
      (c : ℂ) • Matrix.of (fun r s ↦ g (i,(r,s))) := rfl
  have ht (i : J) : Matrix.of (fun r a ↦ (c : ℂ) * (flagRowResidualCovariance (P i) Q * U) r a) =
      (c : ℂ) • (flagRowResidualCovariance (P i) Q * U) := rfl
  rw [show ginibreDualitySpatialNoise (schurFlagLeftNoiseChannel b U)
      (schurFlagRightNoiseChannel P Q U c) g =
      ∑ i, (Uᴴ*schurFlagBlockProjection b i) * (Matrix.of (fun r s ↦ g (i,(r,s)))) *
        (Matrix.of (fun r a ↦ (c : ℂ) * (flagRowResidualCovariance (P i) Q * U) r a)) from
    ginibreDualitySpatialNoise_eq_sum_matrices
      (fun i ↦ Uᴴ * schurFlagBlockProjection b i)
      (fun i ↦ Matrix.of (fun r a ↦ (c : ℂ) * (flagRowResidualCovariance (P i) Q * U) r a)) g]
  simp only [Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_sum,Matrix.sum_mul,hs,ht,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

end NHBandPoisson
