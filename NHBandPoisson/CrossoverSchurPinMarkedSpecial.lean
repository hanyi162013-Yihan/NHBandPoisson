module

public import NHBandPoisson.CrossoverSchurPinShiftedBlock

/-! Gaussian growth and cancellation of the odd pin response for the
actual special determinant at arbitrary spectral marks and base source. -/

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

theorem crossoverSchurPinDirection_neg (D : Matrix T T ℂ) (u : ℂ) :
    crossoverSchurPinDirection (k:=k) (l:=l) D (-u) = -crossoverSchurPinDirection D u := by
  ext (i|i) (j|j) <;> simp [crossoverSchurPinDirection,crossoverSchurPinSourceBlock,Matrix.blockDiagonal] <;> split <;> simp_all

theorem normSq_and_symmetric_error_ginibreRingSpecialRadialFactor_marked (z : F → ℂ) (A H : M)
    (Q : Matrix I F ℂ) (U : Matrix I T ℂ) (X : J → M) (Y : J → ComplexUnitary F) (hU : Uᴴ*U=1)
    (hCov : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef)
    {η : ℝ} (hη : 0<η) (u : ℂ) :
    let C := crossoverSchurPinSpecialMatrix z A Q U X Y
    let G := crossoverSchurPinBlockProduct C η*Real.exp (2*η⁻¹^2*crossoverSchurPinDiagonalEnergy C)
    let cost := ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q H
    let d := (4*(k:ℝ)/3)*η⁻¹^2*cost*‖u‖^2
    let F₀ (v : ℂ) := ginibreRingSpecialRadialFactor z (A+v • H) Q U X Y
    let f (v : ℂ) := ‖F₀ v‖^2
    f u ≤ G*Real.exp d ∧ |(f u+f (-u))/2-‖C.det‖^2| ≤ G*(2*(Real.exp (1/2)+1)*d*Real.exp d) ∧
      ‖(F₀ u+F₀ (-u))/2-C.det‖ ≤ Real.sqrt G*((Real.exp (1/2)+1)*d*Real.exp d) := by
  intro C G cost d F₀ f
  let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U H
  let D₁ := crossoverSchurPinSourceBlock k (-(u • D))
  let D₂ := crossoverSchurPinSourceBlock k (-(u • D)ᴴ)
  have hF : ginibreComplexFrobeniusSq D₁+ginibreComplexFrobeniusSq D₂ =
      ginibreComplexFrobeniusSq (crossoverSchurPinDirection (k:=k) (l:=l) D u) := by
    simp only [crossoverSchurPinDirection,ginibreComplexFrobeniusSq,Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply,norm_zero,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,add_zero,zero_add,D₁,D₂]
  have hE : 2*η⁻¹^2*(ginibreComplexFrobeniusSq D₁+ginibreComplexFrobeniusSq D₂) ≤ d := by
    rw [hF]
    apply (mul_le_mul_of_nonneg_left (ginibreComplexFrobeniusSq_crossoverSchurPinDirection_le H Q U hU hCov u)
      (by positivity : 0≤2*η⁻¹^2)).trans_eq
    dsimp only [d,cost]
    ring
  have hplus : F₀ u=(C+Matrix.fromBlocks D₁ 0 0 D₂).det := by
    change (crossoverSchurPinSpecialMatrix z (A+u • H) Q U X Y).det=_
    rw [crossoverSchurPinSpecialMatrix_source_add]
    rfl
  have hminus : F₀ (-u)=(C-Matrix.fromBlocks D₁ 0 0 D₂).det := by
    change (crossoverSchurPinSpecialMatrix z (A+(-u) • H) Q U X Y).det=_
    rw [crossoverSchurPinSpecialMatrix_source_add,crossoverSchurPinDirection_neg,sub_eq_add_neg]
    rfl
  dsimp only [f]
  rw [hplus,hminus]
  refine ⟨?_,abs_symmetric_normSq_det_add_diagonal_pin_sub_le C D₁ D₂ hη hE,
    norm_symmetric_det_add_diagonal_pin_sub_le C D₁ D₂ hη hE⟩
  simpa only [one_smul,norm_one,one_pow,mul_one] using normSq_det_add_diagonal_pin_le C D₁ D₂ hη hE 1

end NHBandPoisson
