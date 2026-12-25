module

public import NHBandPoisson.CrossoverPhysicalFlatTrace
public import NHBandPoisson.CrossoverPhysicalCausalGauge

/-! Gauge transport preserves the error of the physical causal
approximation in the finite Hilbert–Schmidt norm. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "I" => J×P
local notation "M" => Matrix F F ℂ
local notation "D" => Matrix I I ℂ
local notation "U" => ComplexUnitary F
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

private theorem ginibreComplexFrobeniusSq_unitary_conjTranspose
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] (B : Matrix I₀ I₀ ℂ) (v : ComplexUnitary I₀) :
    ginibreComplexFrobeniusSq (v.val*Bᴴ*v.valᴴ)=ginibreComplexFrobeniusSq B := by
  rw [ginibreComplexFrobeniusSq_eq_trace_re,ginibreComplexFrobeniusSq_eq_trace_re]
  have h :(v.val*Bᴴ*v.valᴴ)ᴴ*(v.val*Bᴴ*v.valᴴ)=v.val*(B*Bᴴ)*v.valᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = v.val*(B*(v.valᴴ*v.val)*Bᴴ)*v.valᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [complexUnitary_conjTranspose_mul,Matrix.mul_one]
  rw [h,Matrix.trace_mul_comm _ v.valᴴ,← Matrix.mul_assoc,complexUnitary_conjTranspose_mul,
    Matrix.one_mul,Matrix.trace_mul_comm]

theorem ginibreComplexFrobeniusSq_crossoverPhysicalGaugedResidual_sub (u : J→U) (Y Z : D) :
    ginibreComplexFrobeniusSq (crossoverPhysicalGaugedResidual u Y-crossoverPhysicalGaugedResidual u Z)=
      2*ginibreComplexFrobeniusSq (Y-Z) := by
  let V := ginibreRingSiteFlavorUnitary u
  have h : crossoverPhysicalGaugedResidual u Y-crossoverPhysicalGaugedResidual u Z=
      Matrix.fromBlocks (0:D) (Y-Z) (-(V.val*(Y-Z)ᴴ*V.valᴴ)) 0 := by
    ext (i|i) (j|j) <;>
      simp [crossoverPhysicalGaugedResidual,Matrix.conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,V]
    abel
  rw [h]
  simp only [ginibreComplexFrobeniusSq,Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,Matrix.neg_apply,norm_neg,
    norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero,add_zero,zero_add]
  rw [← ginibreComplexFrobeniusSq,← ginibreComplexFrobeniusSq,
    ginibreComplexFrobeniusSq_unitary_conjTranspose, two_mul]

set_option maxHeartbeats 1600000 in
theorem ginibreComplexFrobeniusSq_crossoverPhysicalGaugedResidual_causal_error_le
    (x : X) (hL : 3≤l+1) (T D₀ : M) (ε : ℝ) (u : J→U) {W C : ℝ} (hW : 0<W) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let Y := ginibreRingResidualBySite Q T D₀ ε*ginibreRingCutAmplitudeTransfer Q
    let Z := ginibreRingCausalAmplitudeResidual Q T D₀ ε
    (∀ i j,‖Y i j-Z i j‖≤C/Real.sqrt ((l+1:ℝ)*W)) →
    ginibreComplexFrobeniusSq (crossoverPhysicalGaugedResidual u Y-crossoverPhysicalGaugedResidual u Z)≤
      2*((Fintype.card P:ℝ)^2*(4*C^2/W)) := by
  intro Q Y Z hB
  rw [ginibreComplexFrobeniusSq_crossoverPhysicalGaugedResidual_sub]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  apply ginibreComplexFrobeniusSq_sub_le_of_exceptionalCuts _ _ hW ?_ hB
  intro i j hij
  have h := ginibreRingPhysicalCausalResidual_eq_off_exceptionalCuts x hL T D₀ ε i j hij
  dsimp only at h
  rw [← ginibreRingCutAmplitudeTransfer_eq_physical x] at h
  exact h

theorem ginibreRingCausalAmplitudeResidual_eq_physical_frames (x : X) (T D₀ : M) (ε : ℝ) (i j : I) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let H := ginibreFramePhysicalPrefix x
    let Z := (1:M) ⊗ₖ ((ε:ℂ) • D₀)-T ⊗ₖ (1:M)
    ginibreRingCausalAmplitudeResidual Q T D₀ ε i j=
      if j.1 < i.1 then
        (crossoverPhysicalCausalTopFrame (H i.1)*Z*(crossoverPhysicalCausalTopFrame (H j.1))⁻¹ :
          Matrix P P ℂ) i.2 j.2 else 0 := by
  intro Q H Z
  by_cases h : j.1 < i.1
  · let c := ginibreRingFrameNormalScale l
    have hc : c≠0 := ginibreRingFrameNormalScale_ne_zero l
    let _ : Invertible c := invertibleOfNonzero hc
    let A (t : J) := crossoverPhysicalCausalTopFrame (H t)
    have hA (t : J) : IsUnit (A t).det := by
      have h := (ginibreFramePhysicalPrefix_isUnit_det x t).star
      rw [← Matrix.det_conjTranspose] at h
      change IsUnit ((H t)ᴴ ⊗ₖ (1:M)).det
      exact (ginibreKronecker_one_det_inv (H t)ᴴ h).1
    have hScale (t : J) : ginibreRingBlockRows Q t ⊗ₖ (1:M)=c • A t := by
      change (c • (H t)ᴴ) ⊗ₖ (1:M)=c • ((H t)ᴴ ⊗ₖ (1:M))
      rw [Matrix.smul_kronecker]
    have hMat : (c • A i.1)*Z*(c • A j.1)⁻¹=A i.1*Z*(A j.1)⁻¹ := by
      rw [Matrix.inv_smul _ _ (hA j.1)]
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,
        invOf_eq_inv,mul_inv_cancel₀ hc,inv_mul_cancel₀ hc,one_smul]
    simp only [ginibreRingCausalAmplitudeResidual,ite_eq_left h,hScale]
    exact congrArg (fun B : Matrix P P ℂ ↦ B i.2 j.2) hMat
  · simp only [ginibreRingCausalAmplitudeResidual,ite_eq_right h]

end NHBandPoisson
