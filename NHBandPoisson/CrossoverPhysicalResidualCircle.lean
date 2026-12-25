module

public import NHBandPoisson.GinibrePhysicalResidualCompression
public import NHBandPoisson.GinibreRingAugmentedRadialChart
public import NHBandPoisson.CrossoverLinearRingResidualCircle

/-! The physical special interpolation inherits an arbitrarily small
quadratic growth coefficient on the retained inverse chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => Fin k × Fin k
local notation "K[" k "," l "]" => P[k] × Fin l
local notation "A[" k "," l "]" => K[k,l] ⊕ P[k]

set_option maxHeartbeats 4300000 in
theorem exists_norm_det_ginibrePhysicalResidual_circle_le_reserve (k : ℕ)
    {δ β τ θ : ℝ} (hδ : 0<δ) (hβ : 0≤β) (hτ : 0≤τ) (hθ : 0<θ) :
    ∃ b : ℕ, 0<b ∧ ∃ d K : ℝ, 0<d ∧ 0≤K ∧ ∀ {l : ℕ}, 3≤l+1 → b≤l+1 →
    ∀ (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1)),
      x∈ginibreFrameClippingBox β →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : Fin (k+1) → ℂ, (∀ j, ‖z j‖≤1 ∧ ‖z j-a‖≤d) →
      ∀ (S : Fin (l+1) → M[k+1]) (U : Fin (l+1) → ComplexUnitary (Fin (k+1))),
      let g := ginibrePhysicalFrameBackward x
      let h := ginibrePhysicalFrameForward x
      (∀ i, ‖g i-1‖≤d ∧ ‖h i-1‖≤d ∧ ‖S i-1‖≤d) →
      (∀ i, ‖((U i)⁻¹*U (finRotate (l+1) i)).val-1‖≤d) →
      ∀ (T Z : M[k+1]) (ε : ℝ) (Q Y : Matrix A[k+1,l] K[k+1,l] ℂ) (W : Matrix P[k+1] P[k+1] ℂ),
      let H := ginibreFrameTensorPhysicalPrefix x
      let H₀ := ginibreCycleFrameAdjoint l H
      let v : Matrix A[k+1,l] P[k+1] ℂ := ginibreCycleNormalColumns l
      Matrix.fromCols Q (H₀*v)∈Matrix.unitaryGroup A[k+1,l] ℂ →
      Matrix.fromCols Y (H₀⁻¹ᴴ*v*W)∈Matrix.unitaryGroup A[k+1,l] ℂ →
      let e := ginibreCycleModeToRingIndex l P[k+1]
      let R (i : Fin (l+1)) := S i-ginibreRingRadialShift z U i
      let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(U i).val)).submatrix e e
      let Θ := (ginibreRingThetaMatrix g h).submatrix e e
      let Λ := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h U)).submatrix e e
      let D := H₀*ginibreFlavoredCycleDifference l*H₀⁻¹
      let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      let M₀ := (ginibreRingResidualBySite V T Z ε).submatrix e e
      let G := ginibreRingUngaugedAugmented g h R U a
      let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
      ∀ ω : ℂ, ‖(ginibreSpecialGradeSite B Θ Λ D M₀ a ω Q).det‖≤
        ‖(Yᴴ*D*Q).det‖^2*‖G.det‖*
          Real.exp (K*(1+(j:ℝ))+θ*‖ω‖^2*ginibreRingResidualScaleSq V T Z ε) := by
  obtain ⟨d,C,hd,hC,hInverse⟩ := exists_ginibreRingAugmentedRadialChart (k+1) (Nat.succ_pos k) hδ
  obtain ⟨b,hb,K,hK,hBound⟩ := exists_norm_det_ginibreRingResidual_circle_le_linear_reserve
    k hβ hτ hC.le hθ (Fintype.card (P[k+1]⊕P[k+1]))
  refine ⟨b,hb,d,K,hd,hK,?_⟩
  intro l hL hbL x hx a ha z hz S U g h hFields hAngles T Z ε Q Y W Hf H₀ v hQ hY e R B Θ Λ D V M₀ G j ω
  obtain ⟨_,hDet,hOp,hCol,hRow⟩ := hInverse l hL a ha z g h S U hz hFields hAngles
  let ee := Equiv.sumCongr e e
  let ep := (ginibrePairedComplementOrder K[k+1,l] P[k+1]).trans ee
  obtain ⟨C₀,hEq⟩ := exists_ginibrePhysicalResidual_edge_minor hL x R U a T Z ε Q Y W hQ hY
  let f (i : Fin (l+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
  let E := ginibreResidualOffDiagonal
    (ginibreRingResidualBySite V T Z ε*ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f))
  let gminor := ((C₀.valᴴ*(G+ω • E)*C₀.val).submatrix (ep ∘ Sum.inr) (ep ∘ Sum.inr)).det
  have hBound : ‖gminor‖≤‖G.det‖*Real.exp (K*(1+(j:ℝ))+θ*‖ω‖^2*ginibreRingResidualScaleSq V T Z ε) :=
    hBound rfl hL hbL x V T Z ε G C₀ ep hx hDet hOp hCol hRow ω
  have he : (ginibreSpecialGradeSite B Θ Λ D M₀ a ω Q).det=(‖(Yᴴ*D*Q).det‖^2:ℝ) • gminor :=
    hEq ω
  rw [he,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hBound (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm

end NHBandPoisson
