module

public import NHBandPoisson.GinibreRingFrameRowCovariance
public import NHBandPoisson.GinibreRegressionMeanEnergy
public import NHBandPoisson.GinibreSpecialSiteEdge

/-! The scalar regression averaged over three blocks has the stated
two-edge factorization on each row of the actual conditional mean. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l k : ℕ} {C : Type*}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "p" => Equiv.symm (finRotate (l+1))
local notation "n" => finRotate (l+1)

private theorem ginibreRingBlockRows_block_mul (W : Matrix I C ℂ) (i j : J) :
    ginibreRingBlockRows (ginibreRingAmplitudeBlock j*W) i =
      if i=j then ginibreRingBlockRows W i else 0 := by
  ext a b
  by_cases h : i=j <;>
    simp [ginibreRingBlockRows,ginibreRingAmplitudeBlock,Matrix.diagonal_mul,h]

theorem ginibreRingAmplitudeFrame_scalarMean_cols (hL : 3≤l+1)
    (H : J → M) (W : Matrix I C ℂ) (i : J) :
    let V := ginibreRingAmplitudeFrameFromHeights H
    ginibreRingBlockRows
      (ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V (1:M)*W) i =
        ginibreFrameSiteAverage n H (ginibreRingBlockRows W) i := by
  intro V
  let S (j : J) := flagConstraintCovariance (ginibreRingAmplitudeActive j) V
  let M₀ (j : J) := Vᴴ*ginibreRingAmplitudeActive j*W
  have hSummand (j : J) :
      (ginibreRingAmplitudeBlock j*(V*(1:M))*((S j)⁻¹*Vᴴ*ginibreRingAmplitudeActive j))*W =
        ginibreRingAmplitudeBlock j*(V*((S j)⁻¹*M₀ j)) := by
    simp only [M₀,Matrix.mul_one,Matrix.mul_assoc]
  unfold ginibreAmbientFlagMean
  rw [Matrix.sum_mul]
  have hSum :
      (∑ j, (ginibreRingAmplitudeBlock j*(V*(1:M))*((S j)⁻¹*Vᴴ*ginibreRingAmplitudeActive j))*W) =
        ∑ j, ginibreRingAmplitudeBlock j*(V*((S j)⁻¹*M₀ j)) :=
    Finset.sum_congr rfl fun j _ ↦ hSummand j
  change ginibreRingBlockRows
    (∑ j, (ginibreRingAmplitudeBlock j*(V*(1:M))*((S j)⁻¹*Vᴴ*ginibreRingAmplitudeActive j))*W) i=_
  rw [hSum]
  have hRows :
      ginibreRingBlockRows (∑ j, ginibreRingAmplitudeBlock j*(V*((S j)⁻¹*M₀ j))) i =
        ∑ j, ginibreRingBlockRows (ginibreRingAmplitudeBlock j*(V*((S j)⁻¹*M₀ j))) i := by
    ext a b
    simp only [ginibreRingBlockRows,Matrix.submatrix_apply,Matrix.sum_apply,id_eq]
  rw [hRows]
  simp only [ginibreRingBlockRows_block_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  change (V*((S i)⁻¹*M₀ i)).submatrix (Prod.mk i) id=_
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id]
  change ginibreRingBlockRows V i*((S i)⁻¹*M₀ i)=_
  rw [ginibreRingBlockRows_amplitudeFrame]
  have hS : S i=ginibreFrameSmoothedMass n H i := ginibreRingAmplitudeFrame_constraintGram hL _ _
  have hM : M₀ i=(1/3:ℂ) •
      (H (p i)*ginibreRingBlockRows W (p i)+H i*ginibreRingBlockRows W i+H (n i)*ginibreRingBlockRows W (n i)) := by
    unfold M₀ V
    rw [ginibreRingAmplitudeActive_crossGram hL]
    simp only [ginibreRingBlockRows_amplitudeFrame,Matrix.conjTranspose_conjTranspose]
  rw [hS,hM]
  simp only [ginibreFrameSiteAverage,Matrix.mul_assoc]

theorem ginibreRingAmplitudeFrame_scalarMean_smul_frame (V : Matrix I F ℂ)
    {c : ℂ} (hc : c≠0)
    (hV : ∀ i : J, IsUnit (flagConstraintCovariance (ginibreRingAmplitudeActive i) V).det) :
    ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive (c • V) (1:M) =
      ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V (1:M) := by
  unfold ginibreAmbientFlagMean
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_one]
  have h := flagRegressionKernel_smul (ginibreRingAmplitudeActive i) V hc (hV i)
  have h' := congrArg (fun B : Matrix I I ℂ ↦ ginibreRingAmplitudeBlock i*B*ginibreRingAmplitudeActive i) h
  simpa only [Matrix.mul_assoc] using h'

theorem ginibreRingAmplitudeFrame_scalarMean_factor (hL : 3≤l+1)
    (H : J → M) (hH : ∀ i, IsUnit (H i).det)
    (W : Matrix I C ℂ) (i : J) (hS : IsUnit (ginibreFrameSmoothedMass n H i).det) :
    let V := ginibreRingAmplitudeFrameFromHeights H
    let P := ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V (1:M)
    let E := ginibreFrameEdgeDiff n H (ginibreRingBlockRows W)
    ginibreRingBlockRows (((1:Matrix I I ℂ)-P)*W) i =
      ginibreLocalSpecialThetaLeft ((H i)⁻¹*H (p i)) ((H i)⁻¹*H (n i))*E (p i)+
        ginibreLocalSpecialThetaRight ((H i)⁻¹*H (p i)) ((H i)⁻¹*H (n i))*E i := by
  intro V P E
  rw [Matrix.sub_mul,Matrix.one_mul]
  change ginibreRingBlockRows W i-ginibreRingBlockRows (P*W) i=_
  rw [ginibreRingAmplitudeFrame_scalarMean_cols hL H W i,ginibreFrameSiteAverage_sub_eq_edge n H _ hH i hS,
    ginibreLocalSpecialThetaLeft_relative _ _ _ (hH i),ginibreLocalSpecialThetaRight_relative _ _ _ (hH i)]
  simp only [ginibreFrameSiteEdgeOperator,ginibreFrameSmoothedMass,ginibreFrameSiteMass,ginibreTripleWeight,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_assoc,Matrix.conjTranspose_nonsing_inv,
    E,neg_div,neg_smul,Matrix.mul_add,Matrix.mul_neg,Matrix.neg_mul,smul_add,smul_neg,sub_eq_add_neg]

end NHBandPoisson
