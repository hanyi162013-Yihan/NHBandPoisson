module

public import NHBandPoisson.CrossoverPhysicalIdealCalibration
public import NHBandPoisson.CrossoverDeterminantMeshComparison

/-! The physical readout cancels from the Hilbert–Schmidt comparison.
Only the incoming normal, ambient response and ordinary trace move. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology BigOperators

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "I" => J×P
local notation "N" => P⊕P
local notation "H" => Matrix P P ℂ
local notation "A" => Matrix (I⊕I) (I⊕I) ℂ
local notation "S" => Matrix (N⊕(I⊕I)) (N⊕(I⊕I)) ℂ
local notation "D" => Matrix I I ℂ
local notation "U" => ComplexUnitary F
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "HS" => ginibreComplexFrobeniusSq

def crossoverPhysicalNormalWeight (x : X) (y : J→U) (i : J) : H :=
  crossoverPositiveTensor (ginibreFrameSiteMass (ginibreFramePhysicalPrefix x) i) (y i)

def crossoverPhysicalInverseWeight (x : X) (y : J→U) (i : J) : H :=
  crossoverInverseTensor (ginibreFrameSiteMass (ginibreFramePhysicalPrefix x) i) (y i)

def crossoverPhysicalCalibratedPerturbation (x : X) (y : J→U) (G : A) (Z : D) (r s : ℂ) : S :=
  crossoverCalibratedBorder r s
    (crossoverPhysicalBalancedFrame (ginibreFramePhysicalPrefix x) y s)
    (crossoverPhysicalGaugedBorderNormalized x y G Z)

theorem crossoverPhysicalCalibratedPerturbation_trace (x : X) (y : J→U) (G : A) (Z : D)
    (r s : ℂ) (hs : s≠0) :
    (crossoverPhysicalCalibratedPerturbation x y G Z r s).trace=
      -(Fintype.card N:ℂ)+(G⁻¹*crossoverPhysicalGaugedResidual y Z).trace := by
  unfold crossoverPhysicalCalibratedPerturbation
  rw [trace_crossoverCalibratedPhysical _ _ _
    (crossoverPhysicalBalancedFrame_det_isUnit _ (ginibreFramePhysicalPrefix_isUnit_det x) y hs)]
  rfl

theorem ginibreComplexFrobeniusSq_crossoverPhysicalCalibratedPerturbation_sub
    (x : X) (y : J→U) (G K : A) (Z : D) (r s : ℂ) (hs : s≠0) :
    let B := crossoverPhysicalCalibratedPerturbation x y G Z r s
    let C := crossoverIdealBalancedPhysical K
      (crossoverPhysicalNormalWeight x y) (crossoverPhysicalInverseWeight x y)
    HS (B-C)=HS (B.toBlocks₂₂-K)+
      ∑ j : N,∑ i : I⊕I,‖(B.toBlocks₂₁-ginibreRingFrameNormalScale l •
      crossoverBalancedCutColumns : Matrix (I⊕I) N ℂ) i j‖^2 := by
  intro B C
  have hE : B.toBlocks₁₂=C.toBlocks₁₂ := by
    change crossoverCalibratedBorderOutput s
      (((crossoverPhysicalRawNormals x)ᴴ*
        (ginibreAugmentedRightUnitary (ginibreRingSiteFlavorUnitary y)).val)*
        crossoverPhysicalBalancedFrame (ginibreFramePhysicalPrefix x) y s) = _
    exact crossoverPhysicalBalancedNormal_readout x y s hs
  have hB : B-C=Matrix.fromBlocks (0:Matrix N N ℂ) 0 (B.toBlocks₂₁-C.toBlocks₂₁) (B.toBlocks₂₂-K) := by
    ext (i|i) (j|j)
    · change (-(1:Matrix N N ℂ)) i j-(-(1:Matrix N N ℂ)) i j=0
      exact sub_self _
    · change B.toBlocks₁₂ i j-C.toBlocks₁₂ i j=0
      rw [hE,sub_self]
    · rfl
    · rfl
  rw [hB]
  simp only [ginibreComplexFrobeniusSq,Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply,norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero,zero_add,add_zero]
  rw [add_comm]
  rfl

theorem tendsto_sub_det_crossoverPhysicalCalibratedPerturbation_of_response
    (l : ℕ→ℕ) (x : ∀ n,GinibreHermitianComponent (k+1)→RingIncrements (l n+1))
    (y : ∀ n,Fin (l n+1)→U) (a : ℕ→ℂ) (s : ℕ→ℂ) (hs : ∀ n,s n≠0)
    (G K : ∀ n,Matrix (((Fin (l n+1)×P)⊕(Fin (l n+1)×P)))
      (((Fin (l n+1)×P)⊕(Fin (l n+1)×P))) ℂ)
    (Z : ∀ n,Matrix (Fin (l n+1)×P) (Fin (l n+1)×P) ℂ) :
    let B n := crossoverPhysicalCalibratedPerturbation (x n) (y n) (G n) (Z n)
      (((1-‖a n‖^2:ℝ):ℂ)) (s n)
    let C n := crossoverIdealBalancedPhysical (K n)
      (crossoverPhysicalNormalWeight (x n) (y n)) (crossoverPhysicalInverseWeight (x n) (y n))
    (∀ n,(K n).trace=0) →
    Tendsto (fun n ↦ ((G n)⁻¹*crossoverPhysicalGaugedResidual (y n) (Z n)).trace) atTop (𝓝 0) →
    Tendsto (fun n ↦ HS ((B n).toBlocks₂₂-K n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ ∑ j : N,∑ i : (Fin (l n+1)×P)⊕(Fin (l n+1)×P),
      ‖((B n).toBlocks₂₁-ginibreRingFrameNormalScale (l n) • crossoverBalancedCutColumns :
        Matrix ((Fin (l n+1)×P)⊕(Fin (l n+1)×P)) N ℂ) i j‖^2) atTop (𝓝 0) →
    ∀ budget : ℝ,0≤budget → (∀ᶠ n in atTop,HS (C n)≤budget) →
    Tendsto (fun n ↦ (1+B n).det-(1+C n).det) atTop (𝓝 0) := by
  intro B C hK hTrace hAmbient hInput budget hH hC
  have hHS : Tendsto (fun n ↦ HS (B n-C n)) atTop (𝓝 0) := by
    have h := hAmbient.add hInput
    rw [zero_add] at h
    refine h.congr fun n ↦ ?_
    exact (ginibreComplexFrobeniusSq_crossoverPhysicalCalibratedPerturbation_sub
      (x n) (y n) (G n) (K n) (Z n) _ (s n) (hs n)).symm
  have hD : Tendsto (fun n ↦ (B n-C n).trace) atTop (𝓝 0) := by
    simp only [B,C,Matrix.trace_sub,crossoverPhysicalCalibratedPerturbation_trace _ _ _ _ _ _ (hs _),
      trace_crossoverIdealBalancedPhysical,hK,add_zero,add_sub_cancel_left]
    exact hTrace
  have hBound : ∀ᶠ n in atTop,HS (B n)≤2+2*budget := by
    filter_upwards [hHS.eventually_le_const (by norm_num : (0:ℝ)<1),hC] with n h₁ h₂
    have hAdd := ginibreComplexFrobeniusSq_add_le (B n-C n) (C n)
    rw [sub_add_cancel] at hAdd
    linarith only [h₁,h₂,hAdd]
  have hTr : ∀ᶠ n in atTop,(B n).trace.re≤1 := by
    filter_upwards [hTrace.norm.eventually_le_const (by norm_num : ‖(0:ℂ)‖<1)] with n h
    rw [show (B n).trace=-(Fintype.card N:ℂ)+
      ((G n)⁻¹*crossoverPhysicalGaugedResidual (y n) (Z n)).trace from
      crossoverPhysicalCalibratedPerturbation_trace _ _ _ _ _ _ (hs n),Complex.add_re,Complex.neg_re,
      Complex.natCast_re]
    linarith only [h,Complex.re_le_norm (((G n)⁻¹*crossoverPhysicalGaugedResidual (y n) (Z n)).trace),
      Nat.cast_nonneg (α:=ℝ) (Fintype.card N)]
  have hTrC : ∀ᶠ n in atTop,(C n).trace.re≤1 := by
    exact Eventually.of_forall fun n ↦ by
      rw [show (C n).trace=-(Fintype.card N:ℂ) by
        simp only [C,trace_crossoverIdealBalancedPhysical,hK,add_zero],
        Complex.neg_re,Complex.natCast_re]
      linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card N)]
  exact tendsto_sub_det_crossoverMesh_of_HS_trace B C hBound
    (hC.mono (fun n h ↦ by linarith only [h,hH])) hTr hTrC hHS hD

theorem tendsto_det_crossoverPhysicalCalibratedPerturbation_of_response
    (l : ℕ→ℕ) (x : ∀ n,GinibreHermitianComponent (k+1)→RingIncrements (l n+1))
    (y : ∀ n,Fin (l n+1)→U) (a : ℕ→ℂ) (s : ℕ→ℂ) (hs : ∀ n,s n≠0)
    (G K : ∀ n,Matrix (((Fin (l n+1)×P)⊕(Fin (l n+1)×P)))
      (((Fin (l n+1)×P)⊕(Fin (l n+1)×P))) ℂ)
    (Z : ∀ n,Matrix (Fin (l n+1)×P) (Fin (l n+1)×P) ℂ) :
    let B n := crossoverPhysicalCalibratedPerturbation (x n) (y n) (G n) (Z n)
      (((1-‖a n‖^2:ℝ):ℂ)) (s n)
    let C n := crossoverIdealBalancedPhysical (K n)
      (crossoverPhysicalNormalWeight (x n) (y n)) (crossoverPhysicalInverseWeight (x n) (y n))
    (∀ n,(K n).trace=0) →
    Tendsto (fun n ↦ ((G n)⁻¹*crossoverPhysicalGaugedResidual (y n) (Z n)).trace) atTop (𝓝 0) →
    Tendsto (fun n ↦ HS ((B n).toBlocks₂₂-K n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ ∑ j : N,∑ i : (Fin (l n+1)×P)⊕(Fin (l n+1)×P),
      ‖((B n).toBlocks₂₁-ginibreRingFrameNormalScale (l n) • crossoverBalancedCutColumns :
        Matrix ((Fin (l n+1)×P)⊕(Fin (l n+1)×P)) N ℂ) i j‖^2) atTop (𝓝 0) →
    ∀ budget : ℝ,0≤budget → (∀ᶠ n in atTop,HS (C n)≤budget) →
    ∀ z : ℂ,Tendsto (fun n ↦ (1+C n).det) atTop (𝓝 z) →
      Tendsto (fun n ↦ (1+B n).det) atTop (𝓝 z) := by
  intro B C hK hTrace hAmbient hInput budget hH hC z hLim
  have h := tendsto_sub_det_crossoverPhysicalCalibratedPerturbation_of_response l x y a s hs G K Z
    hK hTrace hAmbient hInput budget hH hC
  simpa only [B,C,sub_add_cancel,zero_add] using h.add hLim

end NHBandPoisson
