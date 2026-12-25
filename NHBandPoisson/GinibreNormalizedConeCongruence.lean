module

public import NHBandPoisson.GinibreSimplexFrameReadout
public import NHBandPoisson.HermitianConeUnitaryInvariance

/-! Positive congruence of a mass field changes its sum normalization
by a common unitary conjugation. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

theorem ginibreNormalizeSchurMassField_congruence_exists_unitary
    (A : J→M) (T : M) (hT : IsUnit T) (hA : (∑ i,A i).PosDef) :
    ∃ u : ComplexUnitary F,
      ginibreNormalizeSchurMassField (fun i ↦ T*A i*Tᴴ)=
        fun i ↦ u.val*ginibreNormalizeSchurMassField A i*u.valᴴ := by
  let B (i : J) := T*A i*Tᴴ
  have hTotal : (∑ i,B i)=T*(∑ i,A i)*Tᴴ := by
    simp only [B,Matrix.mul_sum,Matrix.sum_mul]
  have hB : (∑ i,B i).PosDef := by
    rw [hTotal,← Matrix.star_eq_conjTranspose]
    exact hT.posDef_star_right_conjugate_iff.mpr hA
  obtain ⟨S,hS,hSS⟩ := exists_posDef_squareRoot hA
  obtain ⟨Q,hQ,hQQ⟩ := exists_posDef_squareRoot hB
  have hSqrtA : CFC.sqrt (∑ i,A i)=S := by
    rw [← hSS,CFC.sqrt_mul_self S hS.posSemidef.nonneg]
  have hSqrtB : CFC.sqrt (∑ i,B i)=Q := by
    rw [← hQQ,CFC.sqrt_mul_self Q hQ.posSemidef.nonneg]
  let U := Q⁻¹*T*S
  have hUt : Uᴴ=S*Tᴴ*Q⁻¹ := by
    simp only [U,Matrix.conjTranspose_mul,hS.isHermitian.eq,hQ.inv.isHermitian.eq,Matrix.mul_assoc]
  have hQDet := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hSDet := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hUnit : U*Uᴴ=1 := by
    rw [hUt]
    calc
      _ = Q⁻¹*(T*(S*S)*Tᴴ)*Q⁻¹ := by simp only [U,Matrix.mul_assoc]
      _ = Q⁻¹*(Q*Q)*Q⁻¹ := by rw [hSS,← hTotal,← hQQ]
      _ = (Q⁻¹*Q)*(Q*Q⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ hQDet,Matrix.mul_nonsing_inv _ hQDet,Matrix.one_mul]
  let u : ComplexUnitary F := ⟨U,Matrix.mem_unitaryGroup_iff.mpr hUnit⟩
  refine ⟨u,?_⟩
  change ginibreNormalizeSchurMassField B=_
  funext i
  simp only [ginibreNormalizeSchurMassField,hSqrtA,hSqrtB]
  change Q⁻¹*(T*A i*Tᴴ)*Q⁻¹=U*(S⁻¹*A i*S⁻¹)*Uᴴ
  rw [hUt]
  calc
    _ = Q⁻¹*T*(S*S⁻¹)*A i*(S⁻¹*S)*Tᴴ*Q⁻¹ := by
      rw [Matrix.mul_nonsing_inv _ hSDet,Matrix.nonsing_inv_mul _ hSDet]
      simp only [Matrix.mul_one,Matrix.mul_assoc]
    _ = _ := by simp only [U,Matrix.mul_assoc]

theorem ginibreNormalizeSchurMassField_unitary_congruence
    (A : J→M) (u : ComplexUnitary F) (hA : (∑ i,A i).PosDef) :
    ginibreNormalizeSchurMassField (fun i ↦ u.val*A i*u.valᴴ)=
      fun i ↦ u.val*ginibreNormalizeSchurMassField A i*u.valᴴ := by
  let U := u.val
  let B (i : J) := U*A i*Uᴴ
  have hUU : U*Uᴴ=1 := complexUnitary_mul_conjTranspose u
  have hUtU : Uᴴ*U=1 := complexUnitary_conjTranspose_mul u
  have hU : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (Matrix.isUnit_det_of_right_inverse hUU)
  obtain ⟨S,hS,hSS⟩ := exists_posDef_squareRoot hA
  let Q := U*S*Uᴴ
  have hQ : Q.PosDef := hU.posDef_star_right_conjugate_iff.mpr hS
  have hTotal : (∑ i,B i)=U*(∑ i,A i)*Uᴴ := by simp only [B,Matrix.mul_sum,Matrix.sum_mul]
  have hQQ : Q*Q=∑ i,B i := by
    rw [hTotal,← hSS]
    calc
      _ = U*S*(Uᴴ*U)*S*Uᴴ := by simp only [Q,Matrix.mul_assoc]
      _ = _ := by simp only [hUtU,Matrix.mul_one,Matrix.mul_assoc]
  have hAroot : CFC.sqrt (∑ i,A i)=S := by
    rw [← hSS,CFC.sqrt_mul_self S hS.posSemidef.nonneg]
  have hBroot : CFC.sqrt (∑ i,B i)=Q := by
    rw [← hQQ,CFC.sqrt_mul_self Q hQ.posSemidef.nonneg]
  have hSi := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hQi : Q⁻¹=U*S⁻¹*Uᴴ := by
    apply Matrix.inv_eq_left_inv
    calc
      _ = U*S⁻¹*(Uᴴ*U)*S*Uᴴ := by simp only [Q,Matrix.mul_assoc]
      _ = U*(S⁻¹*S)*Uᴴ := by simp only [hUtU,Matrix.mul_one,Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hSi,Matrix.mul_one,hUU]
  change ginibreNormalizeSchurMassField B=_
  funext i
  simp only [ginibreNormalizeSchurMassField,hAroot,hBroot,hQi]
  change (U*S⁻¹*Uᴴ)*(U*A i*Uᴴ)*(U*S⁻¹*Uᴴ)=U*(S⁻¹*A i*S⁻¹)*Uᴴ
  calc
    _ = U*S⁻¹*(Uᴴ*U)*A i*(Uᴴ*U)*S⁻¹*Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [hUtU,Matrix.mul_one,Matrix.mul_assoc]

end NHBandPoisson
