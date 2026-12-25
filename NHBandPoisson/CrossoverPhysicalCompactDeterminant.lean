module

public import NHBandPoisson.CrossoverPhysicalAmbientResponse
public import NHBandPoisson.CrossoverPhysicalIncomingResponse
public import NHBandPoisson.CrossoverPhysicalIdealLimit

/-! The flat-response estimates transfer the ideal balanced determinant
to the actual determinant on a bounded physical chart. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "N" => P⊕P
local notation "M" => Matrix F F ℂ
local notation "H" => Matrix P P ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "I[" l "]" => J[l]×P
local notation "S[" l "]" => I[l]⊕I[l]
local notation "D[" l "]" => Matrix I[l] I[l] ℂ
local notation "A[" l "]" => Matrix S[l] S[l] ℂ
local notation "HS" => ginibreComplexFrobeniusSq
local notation "RHS" => crossoverRectangularFrobeniusSq

set_option maxHeartbeats 4800000 in
theorem tendsto_sub_det_crossoverPhysicalCalibratedPerturbation_of_flat_limits
    (l : ℕ→ℕ) (x : ∀ n,GinibreHermitianComponent (k+1)→RingIncrements (l n+1))
    (y : ∀ n,J[l n]→ComplexUnitary F) (a : ℕ→ℂ) (W : ℕ→ℝ)
    (hW : ∀ n,0<W n) (ha : ∀ n,‖a n‖^2<1)
    (D₀ B₀ : M) (G : ∀ n,A[l n]) (Z : ∀ n,D[l n]) :
    let L n := (l n+1:ℝ)
    let r n := 1-‖a n‖^2
    let s n := Real.sqrt ((3/2)*r n)
    let c n := Real.sqrt (crossoverBrownianTime ((L n/W n)/r n))/L n
    let H₀ n := ginibreFramePhysicalPrefix (x n)
    let P₀ n := crossoverPhysicalBalancedFrame (H₀ n) (y n) (s n)
    let T₀ n : Matrix N N ℂ := Matrix.fromBlocks ((r n:ℂ) • (1:H)) 0 0 (((2/3:ℂ)*(s n:ℂ)) • (1:H))
    let S₀ n := crossoverPhysicalZeroMode (l:=l n) (k:=k) (r n)
    let F₀ n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    let E n := crossoverPhysicalGaugedResidual (y n) (Z n)
    let V n := (ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary (y n))).val*
      crossoverPhysicalRawNormals (x n)
    let C n := crossoverPhysicalGaugedResidual (y n)
      (ginibreRingCausalAmplitudeResidual
        (ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (H₀ n))
        ((((Real.sqrt (L n*W n))⁻¹:ℝ):ℂ) • B₀) D₀ (Real.sqrt (L n*W n))⁻¹)
    let X₀ := crossoverTensorSource D₀ B₀
    let U n := crossoverPhysicalNormalWeight (x n) (y n)
    let Q n := crossoverPhysicalInverseWeight (x n) (y n)
    let K n := crossoverBalancedCutKernel X₀ (U n) (Q n) (c n)
    let A n := crossoverBalancedCausalKernel X₀ (U n) (Q n) (c n)
    let B n := crossoverBalancedCausalDiagonal X₀ (U n) (c n)
    let D n := crossoverIdealBalancedPhysical (A n) (U n) (Q n)
    let D' n := crossoverIdealBalancedPhysical (K n) (U n) (Q n)
    ∀ b : ℝ,0≤b →
    (∀ᶠ n in atTop,‖P₀ n‖≤b ∧ ‖(P₀ n)⁻¹‖≤b ∧ ‖T₀ n‖≤b ∧ ‖(G n)⁻¹‖≤b ∧
      HS (C n)≤b ∧ RHS (V n)≤b ∧ HS (D n)≤b ∧ HS (D' n)≤b) →
    Tendsto (fun n ↦ HS (E n-C n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ ‖(G n)⁻¹-(F₀ n)⁻¹‖) atTop (𝓝 0) →
    Tendsto (fun n ↦ HS ((F₀ n)⁻¹*C n-S₀ n*C n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ RHS ((F₀ n)⁻¹*V n-S₀ n*V n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ ((G n)⁻¹*E n).trace) atTop (𝓝 0) →
    Tendsto (fun n ↦ HS (B n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ (1+crossoverPhysicalCalibratedPerturbation (x n) (y n) (G n) (Z n)
      (r n) (s n)).det-(1+D n).det) atTop (𝓝 0) := by
  intro L r s c H₀ P₀ T₀ S₀ F₀ E V C X₀ U Q K A B D D' b hb hBound hErr hFreeze hAmbient hNormal hTrace hB
  have hr (n : ℕ) : 0<r n := sub_pos.mpr (ha n)
  have hr₀ (n : ℕ) : (r n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (hr n).ne'
  have hs (n : ℕ) : (s n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) (hr n))).ne'
  have hK (n : ℕ) : (P₀ n)⁻¹*(S₀ n*C n)*P₀ n=K n := by
    unfold P₀ S₀ C K U Q H₀ c X₀ s crossoverPhysicalNormalWeight crossoverPhysicalInverseWeight
    exact crossoverPhysicalZeroMode_causal_eq_balancedCut (x n) (y n) D₀ B₀ (hW n) (hr n)
  have hIdeal := tendsto_sub_det_crossoverIdealBalancedCut l X₀ U Q (fun n ↦ (c n:ℂ))
    ⟨b,hb,hBound.mono fun n hn ↦ hn.2.2.2.2.2.2.1⟩ hB
  have hAA := tendsto_crossoverAmbientResponse_error P₀ G F₀ E C S₀ hb
    (hBound.mono fun n hn ↦ ⟨hn.1,hn.2.1⟩)
    (hBound.mono fun n hn ↦ hn.2.2.2.1)
    (hBound.mono fun n hn ↦ hn.2.2.2.2.1) hErr hFreeze hAmbient
  have hNN := tendsto_crossoverIncomingResponse_error P₀ G F₀ S₀ V T₀ hb
    (hBound.mono fun n hn ↦ ⟨hn.2.1,hn.2.2.1⟩)
    (hBound.mono fun n hn ↦ hn.2.2.2.2.2.1) hFreeze hNormal
  have hPhysical := tendsto_sub_det_crossoverPhysicalCalibratedPerturbation_of_response l x y a
    (fun n ↦ (s n:ℂ)) hs G K Z (fun n ↦ trace_crossoverBalancedCutKernel _ _ _ _) hTrace ?_ ?_
    b hb (hBound.mono fun n hn ↦ hn.2.2.2.2.2.2.2)
  · have hCombined := hPhysical.add hIdeal
    rw [zero_add] at hCombined
    refine hCombined.congr fun n ↦ ?_
    abel
  · refine hAA.congr fun n ↦ ?_
    rw [hK]
    rfl
  · refine hNN.congr fun n ↦ ?_
    have hZero : (P₀ n)⁻¹*(S₀ n*V n)*T₀ n=
        ginibreRingFrameNormalScale (l n) • crossoverBalancedCutColumns (L:=l n+1) (k:=k+1) :=
      crossoverPhysicalBalancedNormal_zeroMode (x n) (y n) (hr₀ n) (hs n)
    rw [hZero]
    rfl

set_option maxHeartbeats 4800000 in
theorem tendsto_det_crossoverPhysicalCalibratedPerturbation_of_flat_limits
    (l : ℕ→ℕ) (x : ∀ n,GinibreHermitianComponent (k+1)→RingIncrements (l n+1))
    (y : ∀ n,J[l n]→ComplexUnitary F) (a : ℕ→ℂ) (W : ℕ→ℝ)
    (hW : ∀ n,0<W n) (ha : ∀ n,‖a n‖^2<1)
    (D₀ B₀ : M) (G : ∀ n,A[l n]) (Z : ∀ n,D[l n]) :
    let L n := (l n+1:ℝ)
    let r n := 1-‖a n‖^2
    let s n := Real.sqrt ((3/2)*r n)
    let c n := Real.sqrt (crossoverBrownianTime ((L n/W n)/r n))/L n
    let H₀ n := ginibreFramePhysicalPrefix (x n)
    let P₀ n := crossoverPhysicalBalancedFrame (H₀ n) (y n) (s n)
    let T₀ n : Matrix N N ℂ := Matrix.fromBlocks ((r n:ℂ) • (1:H)) 0 0 (((2/3:ℂ)*(s n:ℂ)) • (1:H))
    let S₀ n := crossoverPhysicalZeroMode (l:=l n) (k:=k) (r n)
    let F₀ n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    let E n := crossoverPhysicalGaugedResidual (y n) (Z n)
    let V n := (ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary (y n))).val*
      crossoverPhysicalRawNormals (x n)
    let C n := crossoverPhysicalGaugedResidual (y n)
      (ginibreRingCausalAmplitudeResidual
        (ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (H₀ n))
        ((((Real.sqrt (L n*W n))⁻¹:ℝ):ℂ) • B₀) D₀ (Real.sqrt (L n*W n))⁻¹)
    let X₀ := crossoverTensorSource D₀ B₀
    let U n := crossoverPhysicalNormalWeight (x n) (y n)
    let Q n := crossoverPhysicalInverseWeight (x n) (y n)
    let K n := crossoverBalancedCutKernel X₀ (U n) (Q n) (c n)
    let A n := crossoverBalancedCausalKernel X₀ (U n) (Q n) (c n)
    let B n := crossoverBalancedCausalDiagonal X₀ (U n) (c n)
    let D n := crossoverIdealBalancedPhysical (A n) (U n) (Q n)
    let D' n := crossoverIdealBalancedPhysical (K n) (U n) (Q n)
    ∀ b : ℝ,0≤b →
    (∀ᶠ n in atTop,‖P₀ n‖≤b ∧ ‖(P₀ n)⁻¹‖≤b ∧ ‖T₀ n‖≤b ∧ ‖(G n)⁻¹‖≤b ∧
      HS (C n)≤b ∧ RHS (V n)≤b ∧ HS (D n)≤b ∧ HS (D' n)≤b) →
    Tendsto (fun n ↦ HS (E n-C n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ ‖(G n)⁻¹-(F₀ n)⁻¹‖) atTop (𝓝 0) →
    Tendsto (fun n ↦ HS ((F₀ n)⁻¹*C n-S₀ n*C n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ RHS ((F₀ n)⁻¹*V n-S₀ n*V n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ ((G n)⁻¹*E n).trace) atTop (𝓝 0) →
    Tendsto (fun n ↦ HS (B n)) atTop (𝓝 0) →
    ∀ z : ℂ,Tendsto (fun n ↦ (1+D n).det) atTop (𝓝 z) →
      Tendsto (fun n ↦ (1+crossoverPhysicalCalibratedPerturbation (x n) (y n) (G n) (Z n)
        (r n) (s n)).det) atTop (𝓝 z) := by
  intro L r s c H₀ P₀ T₀ S₀ F₀ E V C X₀ U Q K A B D D' b hb hBound hErr hFreeze hAmbient hNormal hTrace hB z hz
  have h := tendsto_sub_det_crossoverPhysicalCalibratedPerturbation_of_flat_limits l x y a W hW ha D₀ B₀ G Z
    b hb hBound hErr hFreeze hAmbient hNormal hTrace hB
  simpa only [D,A,U,Q,X₀,c,L,r,s,sub_add_cancel,zero_add] using h.add hz

end NHBandPoisson
