module

public import NHBandPoisson.GinibreRingAugmentedRadialChart
public import NHBandPoisson.GinibreRingResidualCircle

/-! The residual circle estimate uses the inverse supplied by the
local radial and angular chart of the special determinant. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]

local notation "Sites[" L "," k "]" => Fin L × (Fin k × Fin k)
local notation "Indices[" L "," k "]" => Sites[L,k] ⊕ Sites[L,k]
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 3300000 in
theorem exists_norm_det_ginibreRingAugmentedResidual_circle_le_uniform (k : ℕ)
    {Δ β τ : ℝ} (hΔ : 0<Δ) (hβ : 0≤β) (hτ : 0≤τ) :
    ∃ d D : ℝ, 0<d ∧ 0≤D ∧ ∀ {J : Type*} [Fintype J] [DecidableEq J], ∀ {l : ℕ}, 3≤l+1 →
      ∀ (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1)),
      x ∈ ginibreFrameClippingBox β →
      ∀ a : ℂ, Δ≤1-‖a‖^2 →
      ∀ (z : Fin (k+1) → ℂ) (g h S : Fin (l+1) → M[k+1])
        (Y : Fin (l+1) → ComplexUnitary (Fin (k+1))),
      (∀ j, ‖z j‖≤1 ∧ ‖z j-a‖≤d) →
      (∀ i, ‖g i-1‖≤d ∧ ‖h i-1‖≤d ∧ ‖S i-1‖≤d) →
      (∀ i, ‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤d) →
      ∀ (Q : Matrix (Fin (l+1) × Fin (k+1)) (Fin (k+1)) ℂ)
        (T Z : M[k+1]) (ε : ℝ)
        (U : ComplexUnitary (Indices[l+1,k+1])) (e : F ⊕ J ≃ Indices[l+1,k+1]),
      let R (i : Fin (l+1)) := S i-ginibreRingRadialShift z Y i
      let A := ginibreRingUngaugedAugmented g h R Y a
      let f (i : Fin (l+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      let P := ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f)
      let E := ginibreResidualOffDiagonal (ginibreRingResidualBySite Q T Z ε*P)
      let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
      ∀ ω : ℂ, ‖((U.valᴴ*(A+ω • E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
        ‖A.det‖*Real.exp (D*(1+(j:ℝ)^2+‖ω‖^2*ginibreRingResidualScaleSq Q T Z ε)) := by
  obtain ⟨d,C,hd,hC,hInverse⟩ := exists_ginibreRingAugmentedRadialChart (k+1) (Nat.succ_pos k) hΔ
  obtain ⟨D,hD,hBound⟩ := exists_norm_det_ginibreRingResidual_circle_le_uniform (F:=F) k hβ hτ hC.le
  refine ⟨d,D,hd,hD,?_⟩
  intro J _ _ l hl x hx a ha z g h S Y hz hFields hAngle Q T Z ε U e R A f P E j
  obtain ⟨_,hDet,hOp,hCol,hRow⟩ := hInverse l hl a ha z g h S Y hz hFields hAngle
  exact hBound hl x Q T Z ε A U e hx hDet hOp hCol hRow

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem exists_norm_det_ginibreRingAugmentedResidual_circle_le (k : ℕ)
    {Δ β τ : ℝ} (hΔ : 0<Δ) (hβ : 0≤β) (hτ : 0≤τ) :
    ∃ d D : ℝ, 0<d ∧ 0≤D ∧ ∀ {l : ℕ}, 3≤l+1 →
      ∀ (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1)),
      x ∈ ginibreFrameClippingBox β →
      ∀ a : ℂ, Δ≤1-‖a‖^2 →
      ∀ (z : Fin (k+1) → ℂ) (g h S : Fin (l+1) → M[k+1])
        (Y : Fin (l+1) → ComplexUnitary (Fin (k+1))),
      (∀ j, ‖z j‖≤1 ∧ ‖z j-a‖≤d) →
      (∀ i, ‖g i-1‖≤d ∧ ‖h i-1‖≤d ∧ ‖S i-1‖≤d) →
      (∀ i, ‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤d) →
      ∀ (Q : Matrix (Fin (l+1) × Fin (k+1)) (Fin (k+1)) ℂ)
        (T Z : M[k+1]) (ε : ℝ)
        (U : ComplexUnitary (Indices[l+1,k+1])) (e : F ⊕ J ≃ Indices[l+1,k+1]),
      let R (i : Fin (l+1)) := S i-ginibreRingRadialShift z Y i
      let A := ginibreRingUngaugedAugmented g h R Y a
      let f (i : Fin (l+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      let P := ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f)
      let E := ginibreResidualOffDiagonal (ginibreRingResidualBySite Q T Z ε*P)
      let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
      ∀ ω : ℂ, ‖((U.valᴴ*(A+ω • E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
        ‖A.det‖*Real.exp (D*(1+(j:ℝ)^2+‖ω‖^2*ginibreRingResidualScaleSq Q T Z ε)) := by
  obtain ⟨d,D,hd,hD,H⟩ := exists_norm_det_ginibreRingAugmentedResidual_circle_le_uniform (F:=F) k hΔ hβ hτ
  exact ⟨d,D,hd,hD,H (J:=J)⟩

end NHBandPoisson
