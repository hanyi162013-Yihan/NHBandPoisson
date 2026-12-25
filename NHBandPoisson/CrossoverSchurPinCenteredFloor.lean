module

public import NHBandPoisson.CrossoverSchurPinBlockFloor
public import NHBandPoisson.CrossoverSchurPinCenteredSpecial

/-! The physical centered pin has a quadratic determinant error at every
frame, including frames with a singular central matrix. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def crossoverSchurPinBlockProduct (C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (η : ℝ) :=
  crossoverSchurPinFlooredProduct C.toBlocks₁₂ η * crossoverSchurPinFlooredProduct C.toBlocks₂₁ η

theorem crossoverSchurPinBlockProduct_pos (C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) {η : ℝ} (hη : 0<η) :
    0<crossoverSchurPinBlockProduct C η := by
  apply mul_pos <;> apply Finset.prod_pos <;> intro i _ <;> exact (sq_pos_of_pos hη).trans_le (le_max_right _ _)

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "T" => Fin (k*l)
local notation "I" => J × F
local notation "M" => Matrix F F ℂ

theorem normSq_and_error_ginibreRingSpecialRadialFactor_centered_floor (H : M) (Q : Matrix I F ℂ) (U : Matrix I T ℂ)
    (X : J → M) (Y : J → ComplexUnitary F) (hU : Uᴴ*U=1)
    (hCov : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef)
    {η : ℝ} (hη : 0<η) (u : ℂ) :
    let C := crossoverSchurPinSpecialMatrix 0 0 Q U X Y
    let P := crossoverSchurPinBlockProduct C η
    let cost := ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q H
    let t := (2*(k:ℝ)/3)*η⁻¹^2*cost*‖u‖^2
    let f := ‖ginibreRingSpecialRadialFactor 0 (u • H) Q U X Y‖^2
    f ≤ P*Real.exp t ∧ |f-‖C.det‖^2| ≤ P*(2*(Real.exp (1/2)+1)*t*Real.exp t) := by
  intro C P cost t f
  let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U H
  let D₁ := crossoverSchurPinSourceBlock k (-(u • D))
  let D₂ := crossoverSchurPinSourceBlock k (-(u • D)ᴴ)
  obtain ⟨V,Z,hC⟩ := crossoverSchurPinSpecialMatrix_zero_offDiagonal Q U X Y
  have hF : ginibreComplexFrobeniusSq D₁+ginibreComplexFrobeniusSq D₂ =
      ginibreComplexFrobeniusSq (crossoverSchurPinDirection (k:=k) (l:=l) D u) := by
    simp only [crossoverSchurPinDirection,ginibreComplexFrobeniusSq,Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply,norm_zero,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,add_zero,zero_add,D₁,D₂]
  have ht : η⁻¹^2*(ginibreComplexFrobeniusSq D₁+ginibreComplexFrobeniusSq D₂) ≤ t := by
    rw [hF]
    apply (mul_le_mul_of_nonneg_left (ginibreComplexFrobeniusSq_crossoverSchurPinDirection_le H Q U hU hCov u)
      (sq_nonneg η⁻¹)).trans_eq
    dsimp only [t,cost]
    ring
  have he := crossoverSchurPinSpecialMatrix_source_add 0 0 H Q U X Y u
  rw [zero_add,hC] at he
  have hMat : crossoverSchurPinSpecialMatrix 0 (u • H) Q U X Y = Matrix.fromBlocks D₁ V Z D₂ := by
    rw [he,crossoverSchurPinDirection,Matrix.fromBlocks_add]
    simp only [zero_add,add_zero,D₁,D₂,D]
  have hP : P = crossoverSchurPinFlooredProduct V η * crossoverSchurPinFlooredProduct Z η := by
    simp only [P,C,crossoverSchurPinBlockProduct,hC,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁]
  change ‖(crossoverSchurPinSpecialMatrix 0 (u • H) Q U X Y).det‖^2 ≤ _ ∧
    |‖(crossoverSchurPinSpecialMatrix 0 (u • H) Q U X Y).det‖^2-‖(crossoverSchurPinSpecialMatrix 0 0 Q U X Y).det‖^2| ≤ _
  rw [hMat,hC,hP]
  exact normSq_and_error_crossoverSchurPinBlockFloor V Z D₁ D₂ hη ht

end NHBandPoisson
