module

public import NHBandPoisson.CrossoverSchurPinEvenBlock

/-! Flooring the two off-diagonal blocks separately preserves parity,
including on singular fibers. Only the floored base determinant enters
the error estimate. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

theorem normSq_and_error_crossoverSchurPinBlockFloor (B C D E : M) {η x : ℝ} (hη : 0<η)
    (hErr : η⁻¹^2*(ginibreComplexFrobeniusSq D+ginibreComplexFrobeniusSq E) ≤ x) :
    let P := crossoverSchurPinFlooredProduct B η * crossoverSchurPinFlooredProduct C η
    let A := Matrix.fromBlocks D B C E
    let A₀ := Matrix.fromBlocks (0:M) B C (0:M)
    ‖A.det‖^2 ≤ P*Real.exp x ∧ |‖A.det‖^2-‖A₀.det‖^2| ≤ P*(2*(Real.exp (1/2)+1)*x*Real.exp x) := by
  intro P A A₀
  obtain ⟨L,hL,hDL,hNL,hIL⟩ := exists_crossoverSchurPinSpectralFloor B hη
  obtain ⟨R,hR,hDR,hNR,hIR⟩ := exists_crossoverSchurPinSpectralFloor C hη
  let B' := L⁻¹*B
  let C' := R⁻¹*C
  let D' := L⁻¹*D
  let E' := R⁻¹*E
  have hEnergy (T : M) (hT : crossoverSchurPinHS T ≤ Real.sqrt (Fintype.card ι:ℝ)) :
      ginibreComplexFrobeniusSq T ≤ (Fintype.card ι:ℝ) := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hT 2
    simpa only [crossoverSchurPinHS,Real.sq_sqrt (ginibreComplexFrobeniusSq_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)] using hh
  have hBase : ginibreComplexFrobeniusSq B'+ginibreComplexFrobeniusSq C' ≤ 2*(Fintype.card ι:ℝ) := by
    rw [two_mul]
    exact add_le_add (hEnergy B' hNL) (hEnergy C' hNR)
  have hOne (U V : M) (hi : ‖U⁻¹‖≤η⁻¹) :
      ginibreComplexFrobeniusSq (U⁻¹*V) ≤ η⁻¹^2*ginibreComplexFrobeniusSq V :=
    (ginibreComplexFrobeniusSq_mul_le _ _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi 2)
      (ginibreComplexFrobeniusSq_nonneg _))
  have hSize : ginibreComplexFrobeniusSq D'+ginibreComplexFrobeniusSq E' ≤ x := by
    apply le_trans (add_le_add (hOne _ _ hIL) (hOne _ _ hIR))
    simpa only [mul_add] using hErr
  have hfac (z : ℂ) : Matrix.fromBlocks L 0 0 R*crossoverSchurPinBlockPencil B' C' D' E' z =
      crossoverSchurPinBlockPencil B C D E z := by
    simp only [crossoverSchurPinBlockPencil,Matrix.fromBlocks_multiply,Matrix.zero_mul,zero_add,add_zero,smul_zero,
      Matrix.mul_smul,B',C',D',E',← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hL,Matrix.mul_nonsing_inv _ hR,Matrix.one_mul]
  have hDet (z : ℂ) : ‖(crossoverSchurPinBlockPencil B C D E z).det‖^2 =
      P*‖(crossoverSchurPinBlockPencil B' C' D' E' z).det‖^2 := by
    rw [← hfac z,Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,norm_mul,norm_mul,mul_pow,mul_pow,hDL,hDR]
  have hP : 0≤P := by
    dsimp only [P]
    rw [← hDL,← hDR]
    positivity
  have hA := hDet 1
  have hZ := hDet 0
  simp only [crossoverSchurPinBlockPencil,one_smul,zero_smul] at hA hZ
  change ‖(Matrix.fromBlocks D B C E).det‖^2 ≤ _ ∧ |‖(Matrix.fromBlocks D B C E).det‖^2-‖(Matrix.fromBlocks (0:M) B C (0:M)).det‖^2| ≤ _
  rw [hA,hZ,← mul_sub,abs_mul,abs_of_nonneg hP]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hP
    have he := pow_le_pow_left₀ (norm_nonneg _) (norm_det_crossoverSchurPinBlockPencil_le B' C' D' E' hBase hSize 1) 2
    rw [← Real.exp_nat_mul] at he
    simpa only [crossoverSchurPinBlockPencil,one_smul,norm_one,one_pow,one_mul,Nat.cast_ofNat,show (2:ℝ)*(x/2)=x by ring] using he
  · exact mul_le_mul_of_nonneg_left (abs_normSq_det_crossoverSchurPinBlockPencil_sub_le B' C' D' E' hBase hSize) hP

end NHBandPoisson
