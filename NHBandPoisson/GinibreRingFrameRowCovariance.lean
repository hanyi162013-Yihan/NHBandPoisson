module

public import NHBandPoisson.GinibreRingFrameSiteRows
public import NHBandPoisson.GinibreLocalSpecialCoefficients

/-! The actual conditional covariance form on a ring site equals the local
edge form in the adjacent relative frames. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {l k : ℕ} {C : Type*}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "p" => Equiv.symm (finRotate (l+1))
local notation "n" => finRotate (l+1)

private theorem ginibreRingAmplitudeActive_isHermitian (i : J) :
    (ginibreRingAmplitudeActive (k:=k) i).IsHermitian := by
  unfold ginibreRingAmplitudeActive
  rw [Matrix.isHermitian_diagonal_iff]
  intro j
  by_cases hj : Adjacent i j.1 <;> simp [ginibreRingOrdinaryWeight,hj]

theorem flagRegressionKernel_smul {R K : Type*} [Fintype R] [Fintype K] [DecidableEq K]
    (Λ : Matrix R R ℂ) (V : Matrix R K ℂ) {c : ℂ} (hc : c≠0)
    (hV : IsUnit (flagConstraintCovariance Λ V).det) :
    (c • V)*(flagConstraintCovariance Λ (c • V))⁻¹*(c • V)ᴴ =
      V*(flagConstraintCovariance Λ V)⁻¹*Vᴴ := by
  let S := flagConstraintCovariance Λ V
  have hc' : star c≠0 := star_ne_zero.mpr hc
  let u := Units.mk0 (c*star c) (mul_ne_zero hc hc')
  have hS : flagConstraintCovariance Λ (c • V)=u • S := by
    unfold flagConstraintCovariance
    simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Units.smul_def]
    rfl
  rw [hS,Matrix.inv_smul' _ u hV,Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Units.smul_def,Units.val_inv_eq_inv_val]
  change (star c*((c*star c)⁻¹*c)) • (V*S⁻¹*Vᴴ)=_
  rw [show star c*((c*star c)⁻¹*c)=1 by field_simp [hc,hc'],one_smul]

theorem flagRowResidualCovariance_smul_frame
    {R K : Type*} [Fintype R] [Fintype K] [DecidableEq K]
    (Λ : Matrix R R ℂ) (V : Matrix R K ℂ) {c : ℂ} (hc : c≠0)
    (hV : IsUnit (flagConstraintCovariance Λ V).det) :
    flagRowResidualCovariance Λ (c • V)=flagRowResidualCovariance Λ V := by
  unfold flagRowResidualCovariance
  rw [Matrix.mul_assoc Λ,Matrix.mul_assoc Λ,flagRegressionKernel_smul Λ V hc hV]
  simp only [Matrix.mul_assoc]

theorem ginibreRingAmplitudeFrame_conditionalEdgeForm
    (hL : 3≤l+1) (H : J → M) (hH : ∀ j, IsUnit (H j).det)
    (W : Matrix I C ℂ) (i : J)
    (hS : IsUnit (ginibreTripleWeight (H (p i)*(H (p i))ᴴ)
      (H i*(H i)ᴴ) (H (n i)*(H (n i))ᴴ)).det) :
    let A := ginibreRingAmplitudeFrameFromHeights H
    let Λ := ginibreRingAmplitudeActive i
    let T (j : J) := (H j)⁻¹ᴴ*ginibreRingBlockRows W j
    let e (j : J) := (H j)ᴴ*(T (n j)-T j)
    let B := Matrix.fromRows (e (p i)) (e i)
    Wᴴ*flagRowResidualCovariance Λ A*W =
      Bᴴ*ginibreLocalSpecialEdgeCovariance ((H i)⁻¹*H (p i)) ((H i)⁻¹*H (n i))*B := by
  intro A Λ T e B
  let G (j : J) := H j*(H j)ᴴ
  let S := ginibreTripleWeight (G (p i)) (G i) (G (n i))
  let M₀ := ginibreTripleWeightedMean (G (p i)) (G i) (G (n i)) (T (p i)) (T i) (T (n i))
  let Q₀ := ginibreTripleWeightedSquare (G (p i)) (G i) (G (n i)) (T (p i)) (T i) (T (n i))
  have hR (j : J) : (H j)ᴴ*T j=ginibreRingBlockRows W j := by
    unfold T
    rw [← Matrix.mul_assoc,← Matrix.conjTranspose_mul,Matrix.nonsing_inv_mul _ (hH j),
      Matrix.conjTranspose_one,Matrix.one_mul]
  have hHT (j : J) : H j*ginibreRingBlockRows W j=G j*T j := by
    rw [← hR j]
    exact (Matrix.mul_assoc _ _ _).symm
  have hW (j : J) :
      (ginibreRingBlockRows W j)ᴴ*ginibreRingBlockRows W j=(T j)ᴴ*G j*T j := by
    rw [← hR j,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [G,Matrix.mul_assoc]
  have hMean : Aᴴ*Λ*W=M₀ := by
    change (ginibreRingAmplitudeFrameFromHeights H)ᴴ*ginibreRingAmplitudeActive i*W=_
    rw [ginibreRingAmplitudeActive_crossGram hL]
    simp only [ginibreRingBlockRows_amplitudeFrame,Matrix.conjTranspose_conjTranspose,
      hHT,M₀,ginibreTripleWeightedMean]
  have hSquare : Wᴴ*Λ*W=Q₀ := by
    change Wᴴ*ginibreRingAmplitudeActive i*W=_
    rw [ginibreRingAmplitudeActive_crossGram hL]
    simp only [hW,Q₀,ginibreTripleWeightedSquare]
  have hAdj : Wᴴ*Λ*A=M₀ᴴ := by
    have h := congrArg Matrix.conjTranspose hMean
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      (ginibreRingAmplitudeActive_isHermitian (k:=k) i).eq,← Matrix.mul_assoc] at h
    exact h
  have hS' : flagConstraintCovariance Λ A=S := ginibreRingAmplitudeFrame_constraintGram hL H i
  have hForm : Wᴴ*flagRowResidualCovariance Λ A*W =
      ginibreTripleWeightedVariance (G (p i)) (G i) (G (n i)) (T (p i)) (T i) (T (n i)) := by
    rw [flagRowResidualCovariance,Matrix.mul_sub,Matrix.sub_mul,hSquare,hS']
    change Q₀-Wᴴ*(Λ*A*S⁻¹*Aᴴ*Λ)*W=Q₀-M₀ᴴ*S⁻¹*M₀
    have h : Wᴴ*(Λ*A*S⁻¹*Aᴴ*Λ)*W=(Wᴴ*Λ*A)*S⁻¹*(Aᴴ*Λ*W) := by
      simp only [Matrix.mul_assoc]
    rw [h,hAdj,hMean]
  have hE (j : J) : (H j)⁻¹ᴴ*e j=T (n j)-T j := by
    unfold e
    rw [← Matrix.mul_assoc,← Matrix.conjTranspose_mul,Matrix.mul_nonsing_inv _ (hH j),
      Matrix.conjTranspose_one,Matrix.one_mul]
  have hEp : (H (p i))⁻¹ᴴ*e (p i)=T i-T (p i) := by rw [hE,Equiv.apply_symm_apply]
  have hG (j : J) : (G j).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
  rw [hForm,ginibreTripleWeightedVariance_eq_edges _ _ _ _ _ _ (hG _) (hG _) (hG _) hS,
    ← hEp,← hE i]
  rw [ginibreTripleEdgeVariance_eq_relative _ _ _ _ _ (hH _) (hH _)]
  exact (ginibreLocalSpecialEdgeCovariance_form (H (p i)) (H i) (H (n i)) (e (p i)) (e i)).symm

end NHBandPoisson
