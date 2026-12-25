module

public import NHBandPoisson.SchurFlagRingRegressionCoarea
public import NHBandPoisson.SchurFlagOrthonormalFrame
public import NHBandPoisson.SchurFlagSpectralCoordinateSplit

/-! The complementary characteristic determinant is determined by the
ambient characteristic polynomial and the invariant flag action. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise ENNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

def schurFlagCoordinateColumns (U : Matrix R R ℂ) : Matrix R (Fin k) ℂ :=
  U.submatrix id Sum.inl

theorem schurFlagCoordinateColumns_eq_mul (U : Matrix R R ℂ) :
    schurFlagCoordinateColumns U =
      U * (Matrix.fromRows 1 0 : Matrix R (Fin k) ℂ) := by
  ext i j
  change U i (.inl j) = (U * (Matrix.fromRows 1 0 : Matrix R (Fin k) ℂ)) i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp [Matrix.one_apply,eq_comm]

theorem schurFlagCoordinateColumns_changeFrame (x : E) :
    schurFlagCoordinateColumns (schurFlagChangeFrame x) = schurFlagLocalFrame x := by
  ext (i|i) j <;> rfl

theorem charpoly_schurFlagAdaptedBlocks
    (U X : Matrix R R ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (hU : IsUnit U.det) (hX : X * schurFlagCoordinateColumns U = schurFlagCoordinateColumns U * A) :
    X.charpoly = A.charpoly * (U⁻¹ * X * U).toBlocks₂₂.charpoly := by
  let M := U⁻¹ * X * U
  let I : Matrix R (Fin k) ℂ := Matrix.fromRows 1 0
  rw [schurFlagCoordinateColumns_eq_mul] at hX
  have hM : M * I = I * A := by
    calc
      _ = U⁻¹ * (X * (U * I)) := by simp only [M,Matrix.mul_assoc]
      _ = U⁻¹ * ((U*I)*A) := by rw [hX]
      _ = _ := by rw [← Matrix.mul_assoc U⁻¹ (U*I),← Matrix.mul_assoc U⁻¹ U,
        Matrix.nonsing_inv_mul _ hU,Matrix.one_mul]
  have hRead : Matrix.fromRows M.toBlocks₁₁ M.toBlocks₂₁ = Matrix.fromRows A 0 := by
    conv at hM => lhs; rw [← Matrix.fromBlocks_toBlocks M]
    simpa only [I,Matrix.fromBlocks_mul_fromRows,Matrix.fromRows_mul,Matrix.mul_one,
      Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero] using hM
  have h₁ : M.toBlocks₁₁ = A := congrArg Matrix.toRows₁ hRead
  have h₂ : M.toBlocks₂₁ = 0 := congrArg Matrix.toRows₂ hRead
  have hBlocks : M = Matrix.fromBlocks A M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    rw [h₁,h₂]
  have hPoly : M.charpoly = X.charpoly := by
    unfold M
    rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hU,Matrix.one_mul]
  have hp := congrArg Matrix.charpoly hBlocks
  rwa [hPoly,Matrix.charpoly_fromBlocks_zero₂₁] at hp

theorem det_shift_eq_of_charpoly_eq
    (D D' : Matrix (Fin m) (Fin m) ℂ) (hP : D.charpoly = D'.charpoly) (z : ℂ) :
    (D - z • (1 : Matrix (Fin m) (Fin m) ℂ)).det =
      (D' - z • (1 : Matrix (Fin m) (Fin m) ℂ)).det := by
  have h := congrArg (fun p : Polynomial ℂ ↦ p.eval z) hP
  simp only [Matrix.eval_charpoly] at h
  have h₀ (M : Matrix (Fin m) (Fin m) ℂ) :
      Matrix.scalar (Fin m) z - M = -(M - z • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    ext i j
    by_cases hh : i = j <;> simp [Matrix.scalar_apply,hh]
  rw [h₀ D,h₀ D',Matrix.det_neg,Matrix.det_neg] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

def schurFlagUnitaryComplementDetWeight (U : ComplexUnitary R) (z : Fin k → ℂ)
    (X : Matrix R R ℂ) : ℝ≥0∞ :=
  let D := (U.valᴴ * X * U.val).toBlocks₂₂
  ENNReal.ofReal (∏ j : Fin k, ‖(D - z j • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖ ^ 2)

theorem schurFlagComplementDetWeight_eq_unitary
    (x : E) (U : ComplexUnitary R) (T : Matrix (Fin k) (Fin k) ℂ)
    (hT : IsUnit T.det) (hF : schurFlagUnitaryColumns U * T = schurFlagLocalFrame x)
    (X : Matrix R R ℂ)
    (hX : X * schurFlagUnitaryColumns U = schurFlagUnitaryColumns U *
      ((T * schurFlagUpperDirection k m x)*T⁻¹)) :
    schurFlagComplementDetWeight x X =
      schurFlagUnitaryComplementDetWeight U (schurFlagChartEigenvalues x) X := by
  let A := schurFlagUpperDirection k m x
  let B := (T*A)*T⁻¹
  let C := schurFlagChangeFrame x
  have hX' : X * schurFlagCoordinateColumns C = schurFlagCoordinateColumns C * A := by
    change X * schurFlagCoordinateColumns (schurFlagChangeFrame x) =
      schurFlagCoordinateColumns (schurFlagChangeFrame x) * A
    rw [schurFlagCoordinateColumns_changeFrame,← hF,← Matrix.mul_assoc,hX,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_right T (T*A) hT,← Matrix.mul_assoc]
  have hUeq : U.val⁻¹ = U.valᴴ :=
    Matrix.inv_eq_left_inv (complexUnitary_conjTranspose_mul U)
  have hUdet : IsUnit U.val.det := Matrix.isUnit_det_of_left_inverse (complexUnitary_conjTranspose_mul U)
  have hCdet : IsUnit C.det := by simp [C]
  have hP := (charpoly_schurFlagAdaptedBlocks C X A hCdet hX').symm.trans
    (charpoly_schurFlagAdaptedBlocks U.val X B hUdet hX)
  have hB : B.charpoly = A.charpoly := by
    unfold B
    rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hT,Matrix.one_mul]
  rw [hB,hUeq] at hP
  have hD := mul_left_cancel₀ (Matrix.charpoly_monic A).ne_zero hP
  let z := schurFlagChartEigenvalues x
  let D₁ := (C⁻¹ * X * C).toBlocks₂₂
  let D₂ := (U.valᴴ * X * U.val).toBlocks₂₂
  change ENNReal.ofReal (∏ j : Fin k, ‖(D₁ - z j • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖ ^ 2) =
    ENNReal.ofReal (∏ j : Fin k, ‖(D₂ - z j • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖ ^ 2)
  apply congrArg ENNReal.ofReal
  apply Finset.prod_congr rfl
  intro j _
  rw [det_shift_eq_of_charpoly_eq D₁ D₂ hD]
  
end NHBandPoisson
