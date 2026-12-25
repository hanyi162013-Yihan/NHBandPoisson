module

public import NHBandPoisson.CrossoverArcIdealCutComparison

/-! The normalized determinant of the actual centered chart is close to
the forward physical ideal determinant under explicit response bounds. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ
local notation "I" => Matrix (J⊕J) (J⊕J) ℂ
local notation "N" => Unit⊕Unit
local notation "HS" => ginibreComplexFrobeniusSq

set_option maxHeartbeats 6200000 in
theorem norm_crossoverArcCanonicalWeightedBorder_div_sub_ideal_le
    (b y : J→ℝ) (g : J→ℂ) (hG : ∀ i,‖g i‖≤1) (t : ℂ) (R : J→ℂ) (Z : M) (H : ℝ) :
    let D := crossoverRankOneRegularSiteEdge b y R 0
    let B := crossoverArcCanonicalWeightedBorder b y g D Z
    let F := crossoverArcIdealForwardPhysicalBorder b y g t
    let S := crossoverArcGaugedSource y Z
    let T := crossoverArcIdealBackwardPhysicalShift b y g t
    let T₀ := F.toBlocks₁₁-1
    let Δ := crossoverArcIdealPhysicalCutCorrection g t
    let P := B.toBlocks₁₂
    let Q := F.toBlocks₁₂
    let E := F.toBlocks₂₁
    IsUnit D.det →
    HS (crossoverArcCanonicalNormalizedShift (D⁻¹*S) (D⁻¹*P) E)≤H →
    HS (crossoverArcCanonicalNormalizedShift T Q E)≤H →
    HS (crossoverArcCanonicalNormalizedShift (T₀+Δ) Q E)≤H →
    HS (crossoverArcCanonicalNormalizedShift T₀ Q E)≤H →
    ‖B.det/D.det-F.det‖≤Real.exp (4*H-1)*
      (Real.sqrt (HS (D⁻¹*S-T)+2*‖D⁻¹*P-Q‖^2)+Real.sqrt ((9/4:ℝ)*(l+1:ℝ)*‖t‖^2)) := by
  intro D B F S T T₀ Δ P Q E hD h₁ h₂ h₃ h₄
  have hB : B=Matrix.fromBlocks (D+S) P E (0:Matrix N N ℂ) := by
    have h := crossoverArcGaugedSource_eq_diagonal_action y Z
    dsimp only at h
    unfold B crossoverArcCanonicalWeightedBorder
    dsimp only
    rw [h]
    rfl
  have hS : (D⁻¹*S).trace=0 := trace_crossoverRankOneRegularSiteEdge_center_inv_gaugedSource b y R Z hD
  have hT : T.trace=0 := by simp [T,crossoverArcIdealBackwardPhysicalShift,ginibreTrace_fromBlocks]
  have hT₀ : T₀.trace=0 := by
    unfold T₀ F crossoverArcIdealForwardPhysicalBorder
    rw [Matrix.toBlocks_fromBlocks₁₁,Matrix.trace_sub,← Matrix.fromBlocks_one]
    simp only [ginibreTrace_fromBlocks,sub_self]
  have hΔ : Δ.trace=0 := by simp [Δ,crossoverArcIdealPhysicalCutCorrection,ginibreTrace_fromBlocks]
  have hT₁ : (T₀+Δ).trace=0 := by rw [Matrix.trace_add,hT₀,hΔ,add_zero]
  have hOne : (1:I)+T₀=F.toBlocks₁₁ := by unfold T₀; abel
  have hF : Matrix.fromBlocks (1+T₀) Q E (0:Matrix N N ℂ)=F := by
    rw [hOne]
    unfold F crossoverArcIdealForwardPhysicalBorder
    rfl
  have hFirst := norm_det_crossoverArcCanonicalBorder_div_sub_le D S T P Q E hD hS hT h₁ h₂
  have hSecond := norm_det_crossoverArcCanonicalBorder_div_sub_le (1:I) (T₀+Δ) T₀ Q Q E
    (by simp) (by simpa only [inv_one,Matrix.one_mul] using hT₁) hT₀
    (by simpa only [inv_one,Matrix.one_mul] using h₃) h₄
  have hCorr := ginibreComplexFrobeniusSq_crossoverArcIdealPhysicalCutCorrection_le g hG t
  have hCardN : Fintype.card N=2 := by simp
  simp only [← hB,hCardN,Nat.cast_ofNat,show (4*H+1-2:ℝ)=4*H-1 by ring] at hFirst
  simp only [hF,Matrix.det_one,div_one,inv_one,Matrix.one_mul,add_sub_cancel_left,sub_self,norm_zero,
    zero_pow (by decide : 2≠0),mul_zero,add_zero,hCardN,Nat.cast_ofNat,show (4*H+1-2:ℝ)=4*H-1 by ring] at hSecond
  have hCut := det_crossoverArcIdealBackwardPhysicalBorder_eq_corrected b y g t
  change (Matrix.fromBlocks (1+T) Q E (0:Matrix N N ℂ)).det=
    (Matrix.fromBlocks (F.toBlocks₁₁+Δ) Q E (0:Matrix N N ℂ)).det at hCut
  have hCorrected : 1+(T₀+Δ)=F.toBlocks₁₁+Δ := by rw [← add_assoc,hOne]
  rw [hCorrected,← hCut] at hSecond
  calc
    _ ≤ ‖B.det/D.det-(Matrix.fromBlocks (1+T) Q E (0:Matrix N N ℂ)).det‖+
      ‖(Matrix.fromBlocks (1+T) Q E (0:Matrix N N ℂ)).det-F.det‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add hFirst (hSecond.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hCorr) (Real.exp_nonneg _)))

end NHBandPoisson
