module

public import NHBandPoisson.CrossoverArcCanonicalBorderError
public import NHBandPoisson.CrossoverArcPhysicalRegularGauge
public import NHBandPoisson.CrossoverArcPhysicalCausalCoefficients

/-! The centered canonical inverse response splits into the physical
base-source error, local covariance error, and flat causal response. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ
local notation "S" => Matrix (J⊕J) (J⊕J) ℂ
local notation "HS" => ginibreComplexFrobeniusSq

def crossoverArcGaugedSourceLower (y : J→ℝ) (Z : M) : M :=
  let u := crossoverRankOneAngularScalar y
  Matrix.diagonal u*(-Zᴴ)*Matrix.diagonal (conj ∘ u)

def crossoverArcGaugedSource (y : J→ℝ) (Z : M) : S :=
  Matrix.fromBlocks (0:M) Z (crossoverArcGaugedSourceLower y Z) 0

theorem crossoverArcGaugedSource_eq_diagonal_action (y : J→ℝ) (Z : M) :
    let u := crossoverRankOneAngularScalar y
    Matrix.diagonal (Sum.elim (fun _ : J ↦ 1) u)*ginibreResidualOffDiagonal Z*
      Matrix.diagonal (Sum.elim (star ∘ u) (fun _ : J ↦ 1))=crossoverArcGaugedSource y Z := by
  intro u
  ext (i|i) (j|j) <;> simp [crossoverArcGaugedSource,crossoverArcGaugedSourceLower,
    ginibreResidualOffDiagonal,Matrix.diagonal_mul,Matrix.mul_diagonal,u]

theorem ginibreComplexFrobeniusSq_crossoverArcGaugedSourceLower (y : J→ℝ) (Z : M) :
    HS (crossoverArcGaugedSourceLower y Z)=HS Z := by
  simp only [crossoverArcGaugedSourceLower,ginibreComplexFrobeniusSq,Matrix.mul_diagonal,Matrix.diagonal_mul,
    norm_mul,norm_neg,norm_star,Complex.norm_conj,Function.comp_apply,
    norm_crossoverRankOneAngularScalar,one_mul,mul_one,Matrix.neg_apply,Matrix.conjTranspose_apply]
  exact Finset.sum_comm

theorem ginibreComplexFrobeniusSq_crossoverArcGaugedSource (y : J→ℝ) (Z : M) :
    HS (crossoverArcGaugedSource y Z)=2*HS Z := by
  have h : HS (crossoverArcGaugedSource y Z)=HS Z+HS (crossoverArcGaugedSourceLower y Z) := by
    simp only [crossoverArcGaugedSource,ginibreComplexFrobeniusSq,Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply,norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero,add_zero,zero_add]
    exact add_comm _ _
  rw [h,ginibreComplexFrobeniusSq_crossoverArcGaugedSourceLower,two_mul]

theorem crossoverArcGaugedSource_sub (y : J→ℝ) (Z W : M) :
    crossoverArcGaugedSource y Z-crossoverArcGaugedSource y W=crossoverArcGaugedSource y (Z-W) := by
  ext (i|i) (j|j) <;> simp [crossoverArcGaugedSource,crossoverArcGaugedSourceLower,Matrix.conjTranspose_sub,
    Matrix.mul_sub,Matrix.sub_mul,neg_sub]
  abel

theorem crossoverRankOneRegularSiteEdge_zero_eq_blocks (b y : J→ℝ) (R : J→ℂ) :
    let D := crossoverRankOneRegularSiteEdge b y R 0
    D=Matrix.fromBlocks (Matrix.diagonal R) 0 0 D.toBlocks₂₂ := by
  intro D
  have h₀ (i : J) : crossoverRankOneSiteEdgeEquiv l (Sum.inl i)=Sum.inl (i,(0,0)) := rfl
  have h₁ (i : J) : crossoverRankOneSiteEdgeEquiv l (Sum.inr i)=Sum.inr (i,(0,0)) := rfl
  ext (i|i) (j|j)
  · by_cases h : i=j <;>
      simp [D,crossoverRankOneRegularSiteEdge,crossoverRankOneLocalGauged,crossoverLocalGaugedAugmented,
        h₀,crossoverRankOneScalarMatrix,Matrix.submatrix_apply,h]
  · simp [D,crossoverRankOneRegularSiteEdge,crossoverRankOneLocalGauged,crossoverLocalGaugedAugmented,
      h₀,h₁,Matrix.submatrix_apply]
  · simp [D,crossoverRankOneRegularSiteEdge,crossoverRankOneLocalGauged,crossoverLocalGaugedAugmented,
      h₀,h₁,Matrix.submatrix_apply]
  · rfl

private theorem arcInv_fromBlocks_diagonal (B C : M) (hD : IsUnit (Matrix.fromBlocks B 0 0 C).det) :
    (Matrix.fromBlocks B 0 0 C)⁻¹=Matrix.fromBlocks B⁻¹ 0 0 C⁻¹ := by
  rw [Matrix.det_fromBlocks_zero₂₁] at hD
  obtain ⟨hB,hC⟩ := IsUnit.mul_iff.mp hD
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    Matrix.mul_nonsing_inv _ hB,Matrix.mul_nonsing_inv _ hC,Matrix.fromBlocks_one]

theorem trace_crossoverRankOneRegularSiteEdge_center_inv_gaugedSource (b y : J→ℝ) (R : J→ℂ) (Z : M)
    (hD : IsUnit (crossoverRankOneRegularSiteEdge b y R 0).det) :
    ((crossoverRankOneRegularSiteEdge b y R 0)⁻¹*crossoverArcGaugedSource y Z).trace=0 := by
  let D := crossoverRankOneRegularSiteEdge b y R 0
  have h := crossoverRankOneRegularSiteEdge_zero_eq_blocks b y R
  change D=Matrix.fromBlocks (Matrix.diagonal R) 0 0 D.toBlocks₂₂ at h
  have hU : IsUnit (Matrix.fromBlocks (Matrix.diagonal R) 0 0 D.toBlocks₂₂).det := h ▸ hD
  change (D⁻¹*crossoverArcGaugedSource y Z).trace=0
  have hInv := congrArg Inv.inv h
  rw [hInv,arcInv_fromBlocks_diagonal _ _ hU]
  simp only [crossoverArcGaugedSource,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    add_zero,zero_add,ginibreTrace_fromBlocks,Matrix.trace_zero]

theorem ginibreComplexFrobeniusSq_crossoverArcCenteredGaugedSourceResponse_le
    (D : S) (y : J→ℝ) (Z W : M) :
    let F := ginibreFlatAugmentedSiteEdge (l+1) 0
    let K := ginibreFlatEdgeKernel (l+1)
    let L := crossoverArcGaugedSourceLower y W
    let T := Matrix.fromBlocks (0:M) W ((3/2:ℝ) • L) 0
    HS (D⁻¹*crossoverArcGaugedSource y Z-T)≤4*(‖D⁻¹‖^2*(2*HS (Z-W))+
      ‖D⁻¹-F⁻¹‖^2*(2*HS W)+HS (K⁻¹*L-(3/2:ℝ) • L)) := by
  intro F K L T
  let A := D⁻¹*(crossoverArcGaugedSource y Z-crossoverArcGaugedSource y W)
  let B := (D⁻¹-F⁻¹)*crossoverArcGaugedSource y W
  let C := F⁻¹*crossoverArcGaugedSource y W-T
  have hEq : D⁻¹*crossoverArcGaugedSource y Z-T=A+B+C := by
    simp only [A,B,C,Matrix.mul_sub,Matrix.sub_mul]
    abel
  have hA : HS A≤‖D⁻¹‖^2*(2*HS (Z-W)) := by
    unfold A
    rw [crossoverArcGaugedSource_sub,← ginibreComplexFrobeniusSq_crossoverArcGaugedSource]
    exact ginibreComplexFrobeniusSq_mul_le _ _
  have hB : HS B≤‖D⁻¹-F⁻¹‖^2*(2*HS W) := by
    rw [← ginibreComplexFrobeniusSq_crossoverArcGaugedSource]
    exact ginibreComplexFrobeniusSq_mul_le _ _
  have hF : F=Matrix.fromBlocks (1:M) 0 0 K := by simp [F,K,ginibreFlatAugmentedSiteEdge]
  have hU : IsUnit F.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
    (δ:=1) zero_lt_one (by simp)).1
  have hU' : IsUnit (Matrix.fromBlocks (1:M) 0 0 K).det := hF ▸ hU
  have hC : C=Matrix.fromBlocks (0:M) 0 (K⁻¹*L-(3/2:ℝ) • L) 0 := by
    unfold C
    rw [hF,arcInv_fromBlocks_diagonal _ _ hU']
    simp only [T,crossoverArcGaugedSource,Matrix.fromBlocks_multiply,inv_one,Matrix.mul_zero,
      Matrix.zero_mul,Matrix.one_mul,add_zero,zero_add]
    ext (i|i) (j|j) <;> simp [L]
  have hC' : HS C=HS (K⁻¹*L-(3/2:ℝ) • L) := by
    rw [hC]
    simp only [ginibreComplexFrobeniusSq,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,
      norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero,add_zero,zero_add]
  rw [hEq]
  refine (ginibreComplexFrobeniusSq_add_le (A+B) C).trans ?_
  have hBound := (ginibreComplexFrobeniusSq_add_le A B).trans
    (mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num))
  have hC₀ := ginibreComplexFrobeniusSq_nonneg C
  rw [hC'] at hC₀
  linarith only [hBound,hC',hC₀]

end NHBandPoisson
