module

public import NHBandPoisson.GaussianConstraintFreeCovariance

/-! The precision restricted to the exact closing graph is the inverse
of the free coordinates' regression covariance. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

variable {F J : Type*} [Fintype F] [Fintype J] [DecidableEq F] [DecidableEq J]

def gaussianConstraintGraphEmbedding (A : Matrix J (F ⊕ J) ℂ) : Matrix (F ⊕ J) F ℂ :=
  (Matrix.fromRows gaussianConstraintFreeReadout A)⁻¹*gaussianConstraintFreeReadoutᴴ

theorem isUnit_det_gaussianConstraintGraphReadout (A : Matrix J (F ⊕ J) ℂ)
    (hA : IsUnit A.toCols₂.det) :
    IsUnit (Matrix.fromRows (gaussianConstraintFreeReadout (F:=F) (J:=J)) A).det := by
  have hV : Matrix.fromRows (gaussianConstraintFreeReadout (F:=F) (J:=J)) A =
      Matrix.fromBlocks 1 0 A.toCols₁ A.toCols₂ := by
    ext (i|i) (j|j) <;> rfl
  rw [hV,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
  exact hA

theorem gaussianConstraintGraphEmbedding_mulVec_of_closed (A : Matrix J (F ⊕ J) ℂ)
    (hA : IsUnit A.toCols₂.det) (z : F ⊕ J → ℂ) (hz : A *ᵥ z=0) :
    gaussianConstraintGraphEmbedding A *ᵥ (gaussianConstraintFreeReadout *ᵥ z)=z := by
  let B := gaussianConstraintFreeReadout (F:=F) (J:=J)
  let V := Matrix.fromRows B A
  have hV : IsUnit V.det := isUnit_det_gaussianConstraintGraphReadout A hA
  have hBstar : Bᴴ=Matrix.fromRows 1 0 := by
    change (Matrix.fromCols (1:Matrix F F ℂ) (0:Matrix F J ℂ))ᴴ=_
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero]
  have hR : Bᴴ *ᵥ (B *ᵥ z)=V *ᵥ z := by
    rw [hBstar,show V=Matrix.fromRows B A from rfl,Matrix.fromRows_mulVec,Matrix.fromRows_mulVec,
      Matrix.one_mulVec,Matrix.zero_mulVec,hz]
  change (V⁻¹*Bᴴ) *ᵥ (B *ᵥ z)=z
  rw [← Matrix.mulVec_mulVec,hR,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hV,Matrix.one_mulVec]

theorem gaussianConstraintGraphEmbedding_precision
    {S : Matrix (F ⊕ J) (F ⊕ J) ℂ} (hS : S.PosDef)
    (A : Matrix J (F ⊕ J) ℂ) (hA : IsUnit A.toCols₂.det)
    (hQ : (gaussianConstraintCovariance S A).PosDef) :
    let B := gaussianConstraintFreeReadout (F:=F) (J:=J)
    let P := gaussianConstraintResidual S A
    let T := gaussianConstraintGraphEmbedding A
    B*T=1 ∧ A*T=0 ∧
      Tᴴ*S⁻¹*T=(B*(P*S*Pᴴ)*Bᴴ)⁻¹ := by
  intro B P T
  let V := Matrix.fromRows B A
  let C := B*(P*S*Pᴴ)*Bᴴ
  have hSdet := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have hQdet := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have hVdet : IsUnit V.det := isUnit_det_gaussianConstraintGraphReadout A hA
  have hBstar : Bᴴ=Matrix.fromRows 1 0 := by
    change (Matrix.fromCols (1:Matrix F F ℂ) (0:Matrix F J ℂ))ᴴ=_
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero]
  have hVT : V*T=Bᴴ := by
    change V*(V⁻¹*Bᴴ)=_
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hVdet,Matrix.one_mul]
  have hBTAT : B*T=1 ∧ A*T=0 := by
    rw [show V=Matrix.fromRows B A from rfl,Matrix.fromRows_mul,hBstar] at hVT
    exact Matrix.fromRows_inj hVT
  obtain ⟨hBT,hAT⟩ := hBTAT
  have hAP : A*P=0 := mul_gaussianConstraintResidual S A hQdet
  have hPT : P*T=T := by
    change (1-gaussianConstraintRegression S A*A)*T=_
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hAT,Matrix.mul_zero,sub_zero]
  have hTBP : T*B*P=P := by
    have h : V*(T*B*P)=V*P := by
      rw [← Matrix.mul_assoc V (T*B) P,← Matrix.mul_assoc V T B,hVT,hBstar,
        Matrix.fromRows_mul,Matrix.fromRows_mul,Matrix.one_mul,Matrix.zero_mul,
        show V=Matrix.fromRows B A from rfl,Matrix.fromRows_mul,hAP,Matrix.zero_mul]
    have hh := congrArg (fun X : Matrix (F ⊕ J) (F ⊕ J) ℂ ↦ V⁻¹*X) h
    simpa only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hVdet,Matrix.one_mul] using hh
  have hAdj : Pᴴ*Bᴴ*Tᴴ=Pᴴ := by
    rw [← Matrix.conjTranspose_mul,← Matrix.conjTranspose_mul,← Matrix.mul_assoc T B P,hTBP]
  have hPS : P*S*Pᴴ=P*S := by
    rw [gaussianConstraintResidual_covariance_eq S A hQdet]
    change _=(1-gaussianConstraintRegression S A*A)*S
    rw [Matrix.sub_mul,Matrix.one_mul]
  have hCP : C*(Tᴴ*S⁻¹*T)=1 := by
    calc
      _ = B*(P*S*(Pᴴ*Bᴴ*Tᴴ))*S⁻¹*T := by unfold C; simp only [Matrix.mul_assoc]
      _ = B*(P*S*Pᴴ)*S⁻¹*T := by rw [hAdj]
      _ = B*(P*(S*S⁻¹))*T := by rw [hPS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hSdet,Matrix.mul_one,Matrix.mul_assoc,hPT,hBT]
  exact ⟨hBT,hAT,(Matrix.inv_eq_right_inv hCP).symm⟩

end NHBandPoisson
