module

public import NHBandPoisson.GinibreRingEdgeCovarianceBlocks
public import NHBandPoisson.GinibreRingSpecialSourceSplit
public import NHBandPoisson.GinibreSpecialCompressionFactor

/-! The conditional special determinant is the scalar edge compression
with the explicit microscopic residual in its off-diagonal blocks. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix I F ℂ
local notation "P" => Fin (k*l)
local notation "A" => J × (F × F)
local notation "p" => Equiv.symm (finRotate (l+1))
local notation "n" => finRotate (l+1)
local notation "layout" => Equiv.symm (Equiv.prodAssoc J F F)

theorem ginibreSub_kronecker {R S : Type*}
    (B C : Matrix R R ℂ) (G : Matrix S S ℂ) :
    (B-C) ⊗ₖ G=(B ⊗ₖ G)-(C ⊗ₖ G) := by
  ext i j
  simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply,sub_mul]

def ginibreRingFlavoredFrameDifference (H : J → M) : Matrix A A ℂ :=
  (ginibreRingFrameDifference H ⊗ₖ (1:M)).submatrix layout layout

theorem ginibreRingScalarRegression_eq_flavored_theta_mul_difference (hL : 3≤l+1)
    (H : J → M) (hH : ∀ i, IsUnit (H i).det)
    (hS : ∀ i, IsUnit (ginibreFrameSmoothedMass n H i).det)
    {c : ℂ} (hc : c≠0) :
    let V₀ := c • ginibreRingAmplitudeFrameFromHeights H
    let g (i : J) := (H i)⁻¹*H (p i)
    let h (i : J) := (H i)⁻¹*H (n i)
    ((1 : Matrix (I×F) (I×F) ℂ) -
      ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V₀ (1:M) ⊗ₖ (1:M)).submatrix
        layout layout = ginibreRingThetaMatrix g h * ginibreRingFlavoredFrameDifference H := by
  intro V₀ g h
  have hΘ : ginibreRingThetaMatrix g h=(ginibreRingSpatialTheta H ⊗ₖ (1:M)).submatrix layout layout := rfl
  rw [hΘ,ginibreRingFlavoredFrameDifference,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,← ginibreRingSpatialScalarRegression_eq_theta_mul_difference hL H hH hS hc,
    ginibreSub_kronecker,Matrix.one_kronecker_one]

theorem ginibreRingFlavorConditionalCovariance_eq_edge (hL : 3≤l+1)
    (H : J → M) (hH : ∀ i, IsUnit (H i).det)
    (hS : ∀ i, IsUnit (ginibreFrameSmoothedMass n H i).det)
    {c : ℂ} (hc : c≠0) (Y : J → ComplexUnitary F) :
    let V₀ := c • ginibreRingAmplitudeFrameFromHeights H
    let g (i : J) := (H i)⁻¹*H (p i)
    let h (i : J) := (H i)⁻¹*H (n i)
    let D := ginibreRingFlavoredFrameDifference H
    ((∑ i, flagRowResidualCovariance (ginibreRingAmplitudeActive i) V₀ ⊗ₖ (Y i).valᴴ).submatrix
        layout layout) = Dᴴ*ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)*D := by
  intro V₀ g h D
  let R (i : J) := ginibreRingPairEdgeRows (k:=k) i
  let K (i : J) := ginibreLocalSpecialEdgeCovariance (g i) (h i)
  let C := ginibreRingFrameDifference H
  rw [← ginibreRingEdgeBlocks_eq_sum_pair_compressions]
  change _=((C ⊗ₖ (1:M)).submatrix layout layout)ᴴ *
    ((∑ i, ((R i)ᴴ*K i*R i) ⊗ₖ (Y i).valᴴ).submatrix layout layout)*
    (C ⊗ₖ (1:M)).submatrix layout layout
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.mul_sum,Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [ginibreRingAmplitudeCovariance_eq_difference hL H hH hc i (hS i),
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

set_option maxHeartbeats 2600000 in
theorem det_ginibreRingSpecialRadialFactor_eq_edgeCompression (hL : 3≤l+1)
    (H : J → M) (hH : ∀ i, IsUnit (H i).det)
    (hS : ∀ i, IsUnit (ginibreFrameSmoothedMass n H i).det)
    {c : ℂ} (hc : c≠0)
    (z : F → ℂ) (a : ℂ) (T Z : M) (ε : ℝ)
    (U : Matrix I P ℂ) (hU : Uᴴ*U=1)
    (X : J → M) (Y : J → ComplexUnitary F) (hz : Matrix.diagonal z=a • (1:M)+(ε:ℂ) • Z) :
    let V₀ := c • ginibreRingAmplitudeFrameFromHeights H
    let U₁ := (U ⊗ₖ (1:M)).submatrix layout id
    let g (i : J) := (H i)⁻¹*H (p i)
    let h (i : J) := (H i)⁻¹*H (n i)
    let B := ginibreRingFlavorDiagonal (fun i ↦ X i*(Y i).val)
    let Θ := ginibreRingThetaMatrix g h
    let K := ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)
    let D := ginibreRingFlavoredFrameDifference H
    let E := (ginibreRingResidualBlock V₀ T Z ε).submatrix layout layout
    let F₀ := U₁ᴴ*E*U₁
    ginibreRingSpecialRadialFactor z (a • (1:M)+T) V₀ U X Y =
      (ginibreSpecialSiteCompressed B Θ K D a U₁+Matrix.fromBlocks 0 F₀ (-F₀ᴴ) 0).det := by
  intro V₀ U₁ g h B Θ K D E F₀
  rw [det_ginibreRingSpecialRadialFactor_eq_scalar_add_residual z a T Z ε V₀ U X Y hU hz]
  let G := (1:Matrix (I×F) (I×F) ℂ) -
    (ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V₀ (1:M) ⊗ₖ (1:M))
  have hC : (∑ i, flagRowResidualCovariance (ginibreRingAmplitudeActive i) V₀ ⊗ₖ (Y i).valᴴ).submatrix
      layout layout=Dᴴ*K*D := ginibreRingFlavorConditionalCovariance_eq_edge hL H hH hS hc Y
  have hG : G.submatrix layout layout=Θ*D :=
    ginibreRingScalarRegression_eq_flavored_theta_mul_difference hL H hH hS hc
  have hM : (a • G+ginibreRingResidualBlock V₀ T Z ε).submatrix layout layout=a • (Θ*D)+E := by
    calc
      _ = a • (G.submatrix layout layout)+E := rfl
      _ = _ := by rw [hG]
  rw [hC,hM]
  have hTop : U₁ᴴ*(a • (Θ*D)+E)*U₁=a • (U₁ᴴ*(Θ*D)*U₁)+F₀ := by
    simp only [F₀,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  have hBottom : -(U₁ᴴ*(a • (Θ*D)+E)ᴴ*U₁)=(-star a) • (U₁ᴴ*(Θ*D)ᴴ*U₁)-F₀ᴴ := by
    have h := congrArg (fun C : Matrix (P×F) (P×F) ℂ ↦ -Cᴴ) hTop
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] at h ⊢
    rw [h,sub_eq_add_neg,neg_smul,neg_add_rev,add_comm]
  congr 1
  change Matrix.fromBlocks (U₁ᴴ*B*U₁) (U₁ᴴ*(a • (Θ*D)+E)*U₁)
    (-(U₁ᴴ*(a • (Θ*D)+E)ᴴ*U₁)) (U₁ᴴ*(Dᴴ*K*D)*U₁)=_
  rw [ginibreSpecialSiteCompressed,Matrix.fromBlocks_add,hTop,hBottom,sub_eq_add_neg,add_zero,add_zero]

end NHBandPoisson
