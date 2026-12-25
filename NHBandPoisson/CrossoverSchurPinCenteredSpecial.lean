module

public import NHBandPoisson.CrossoverSchurPinRegularizedDet

/-! At zero spectral marks and zero base source the entire relative
trace of the actual special pencil vanishes, at every pin radius. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "T" => Fin (k*l)
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "S" => GinibreDualityFlavorIndex (k*l) k

theorem crossoverSchurPinSpecialMatrix_zero_offDiagonal (Q : Matrix I F ℂ) (U : Matrix I T ℂ)
    (X : J → M) (Y : J → ComplexUnitary F) :
    ∃ B C : Matrix (T × F) (T × F) ℂ,
      crossoverSchurPinSpecialMatrix 0 0 Q U X Y = Matrix.fromBlocks 0 B C 0 := by
  let A := crossoverSchurPinSpecialMatrix 0 0 Q U X Y
  refine ⟨A.toBlocks₁₂,A.toBlocks₂₁,?_⟩
  ext (i|i) (j|j) <;> first | rfl | simp [crossoverSchurPinSpecialMatrix,ginibreFormalSpecialMatrix,
    ginibreProjectedFlagMean,Matrix.blockDiagonal]

theorem trace_inv_crossoverSchurPinSpecialMatrix_zero_mul_direction (Q : Matrix I F ℂ) (U : Matrix I T ℂ)
    (X : J → M) (Y : J → ComplexUnitary F) (D : Matrix T T ℂ) (u : ℂ)
    (hC : IsUnit (crossoverSchurPinSpecialMatrix 0 0 Q U X Y).det) :
    ((crossoverSchurPinSpecialMatrix 0 0 Q U X Y)⁻¹ * crossoverSchurPinDirection D u).trace = 0 := by
  obtain ⟨B,C,h⟩ := crossoverSchurPinSpecialMatrix_zero_offDiagonal Q U X Y
  rw [h] at hC ⊢
  exact trace_inv_offDiagonal_mul_diagonal B C _ _ hC

theorem ginibreComplexFrobeniusSq_crossoverSchurPinDirection_le (H : M) (Q : Matrix I F ℂ) (U : Matrix I T ℂ)
    (hU : Uᴴ*U=1) (hCov : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef)
    (u : ℂ) :
    let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U H
    let cost := ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q H
    ginibreComplexFrobeniusSq (crossoverSchurPinDirection (k:=k) (l:=l) D u) ≤
      (2*(k:ℝ)/3)*cost*‖u‖^2 := by
  intro D cost
  have hD : ginibreComplexFrobeniusSq D ≤ (1/3)*cost := by
    rw [ginibreComplexFrobeniusSq_eq_trace_re]
    exact (trace_re_schurFlagCompressionGram_le U hU (ginibreAmbientFlagMean ginibreRingAmplitudeBlock
      ginibreRingAmplitudeActive Q H)).trans_eq (trace_re_ginibreRingAmbientFlagMean_adjoint_mul Q H hCov)
  rw [crossoverSchurPinDirection_sq]
  calc
    _ ≤ (2*(k:ℝ))*‖u‖^2*((1/3)*cost) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by ring

theorem normSq_ginibreRingSpecialRadialFactor_centered_pin_le (H : M) (Q : Matrix I F ℂ) (U : Matrix I T ℂ)
    (X : J → M) (Y : J → ComplexUnitary F) (hU : Uᴴ*U=1)
    (hCov : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef)
    (hC : IsUnit (crossoverSchurPinSpecialMatrix 0 0 Q U X Y).det) (u : ℂ) :
    let C := crossoverSchurPinSpecialMatrix 0 0 Q U X Y
    let cost := ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q H
    ‖ginibreRingSpecialRadialFactor 0 (u • H) Q U X Y‖^2 ≤ ‖C.det‖^2 *
      Real.exp ((2*(k:ℝ)/3)*‖C⁻¹‖^2*cost*‖u‖^2) := by
  intro C cost
  let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U H
  have he := crossoverSchurPinSpecialMatrix_source_add 0 0 H Q U X Y u
  rw [zero_add] at he
  change ‖(crossoverSchurPinSpecialMatrix 0 (u • H) Q U X Y).det‖^2 ≤ _
  rw [he]
  apply (norm_det_add_sq_le_exp_relativeTrace C (crossoverSchurPinDirection D u) hC).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [trace_inv_crossoverSchurPinSpecialMatrix_zero_mul_direction _ _ _ _ D u hC,Complex.zero_re,mul_zero,zero_add]
  calc
    _ ≤ ‖C⁻¹‖^2*((2*(k:ℝ)/3)*cost*‖u‖^2) := mul_le_mul_of_nonneg_left
      (ginibreComplexFrobeniusSq_crossoverSchurPinDirection_le H Q U hU hCov u) (sq_nonneg _)
    _ = _ := by ring

end NHBandPoisson
