module

public import NHBandPoisson.GinibreRingFrameModeReadout
public import NHBandPoisson.GinibreScalarComplementInvariance

/-! Tensoring the amplitude complement and passing to the cyclic mode
coordinates preserves its orthonormality and its complementary projector. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J×F
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "A" => (P×Fin l)⊕P
local notation "layout" => Equiv.symm (Equiv.prodAssoc J F F)

theorem ginibreFrameSmoothedMass_posDef (H : J → M)
    (hH : ∀ i, IsUnit (H i).det) (i : J) :
    (ginibreFrameSmoothedMass (finRotate (l+1)) H i).PosDef := by
  have hG (i : J) : (H i*(H i)ᴴ).PosDef :=
    Matrix.PosDef.mul_conjTranspose_self _ (Matrix.vecMul_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (hH i)))
  unfold ginibreFrameSmoothedMass ginibreFrameSiteMass
  exact (((hG _).add (hG _)).add (hG _)).smul (Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩)

theorem isUnit_det_ginibreFrameSmoothedMass (H : J → M)
    (hH : ∀ i, IsUnit (H i).det) (i : J) :
    IsUnit (ginibreFrameSmoothedMass (finRotate (l+1)) H i).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (ginibreFrameSmoothedMass_posDef H hH i).isUnit

theorem ginibreRingAmplitudeFrame_constraintGram_scaled_posDef (hL : 3≤l+1) (H : J → M)
    (hH : ∀ i, IsUnit (H i).det) {c : ℂ} (hc : c≠0) (i : J) :
    (flagConstraintCovariance (ginibreRingAmplitudeActive i)
      (c • ginibreRingAmplitudeFrameFromHeights H)).PosDef := by
  let F₀ := ginibreRingAmplitudeFrameFromHeights H
  have hG : flagConstraintCovariance (ginibreRingAmplitudeActive i) (c • F₀)=
      (c*star c) • flagConstraintCovariance (ginibreRingAmplitudeActive i) F₀ := by
    simp only [flagConstraintCovariance,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [hG,show c*star c=(Complex.normSq c:ℂ) by rw [Complex.star_def,Complex.mul_conj]]
  have hp : (0:ℂ)<(Complex.normSq c:ℂ) := Complex.pos_iff.mpr ⟨Complex.normSq_pos.mpr hc,rfl⟩
  have hF : flagConstraintCovariance (ginibreRingAmplitudeActive i) F₀=
      ginibreFrameSmoothedMass (finRotate (l+1)) H i := ginibreRingAmplitudeFrame_constraintGram hL H i
  rw [hF]
  exact (ginibreFrameSmoothedMass_posDef H hH i).smul hp

theorem ginibreRingAmplitudeComplement_mode_grams
    (H : J → M) (U : Matrix I (Fin (k*l)) ℂ) (hU : Uᴴ*U=1)
    (hP : let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
      U*Uᴴ+V*Vᴴ=1) :
    let e := (ginibreCycleModeToRingIndex l P).trans layout
    let Q := (U ⊗ₖ (1:M)).submatrix e id
    let C : Matrix A P ℂ := ginibreCycleFrameAdjoint l (fun i ↦ H i ⊗ₖ (1:M))*ginibreCycleNormalColumns l
    Qᴴ*Q=1 ∧ Q*Qᴴ+C*Cᴴ=1 := by
  intro e Q C
  let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
  let U₁ := U ⊗ₖ (1:M)
  let V₁ := V ⊗ₖ (1:M)
  have hC : C=V₁.submatrix e id := (ginibreRingAmplitudeFrame_in_modes H).symm
  have h₁ : U₁ᴴ*U₁=1 := by
    simp only [U₁,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,hU,Matrix.one_kronecker_one]
  have hP' : U*Uᴴ+V*Vᴴ=1 := hP
  have h₂ : U₁*U₁ᴴ+V₁*V₁ᴴ=1 := by
    simp only [U₁,V₁,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,← Matrix.add_kronecker,hP',Matrix.one_kronecker_one]
  constructor
  · change (U₁.submatrix e id)ᴴ*U₁.submatrix e id=1
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,h₁]
  · change U₁.submatrix e id*(U₁.submatrix e id)ᴴ+C*Cᴴ=1
    rw [hC,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ e id e Function.bijective_id,
      ← Matrix.submatrix_mul _ _ e id e Function.bijective_id]
    change (U₁*U₁ᴴ+V₁*V₁ᴴ).submatrix e e=1
    rw [h₂,Matrix.submatrix_one_equiv]

def ginibreRingModeComplementEquiv (l k : ℕ) : ((Fin k×Fin k)×Fin l) ≃ (Fin (k*l)×Fin k) :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_prod,Fintype.card_fin]; ring)

end NHBandPoisson
