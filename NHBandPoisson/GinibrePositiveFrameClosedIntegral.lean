module

public import NHBandPoisson.GinibreFrameClosedHaarIntegral
public import NHBandPoisson.GinibrePositiveFrameCone

/-! The actual marked positive integral in exact closing coordinates and its tangent action. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => HermitianMatrixCoordinates (k+1)

theorem ginibrePositiveFramePartition_eq_closedRemainders (W : ℕ) (q : ℝ) :
    ginibrePositiveFramePartition (k:=k+1) (n:=n) W q =
      ∫⁻ x : Fin n → X,
        let y := ginibreFrameCloseCoordinates x
        let V := ∑ i, ginibreFramePairRemainder q (y i,y ((finRotate (n+1)).symm i))
        ENNReal.ofReal (Real.exp (-ginibreFrameHaarLogDensity (y (Fin.last n))-
          (W:ℝ)*(ginibrePositiveFrameQuadratic q y+V))) := by
  unfold ginibrePositiveFramePartition
  rw [ginibreConeSimplexPartition_eq_triangularHaar (measurable_ginibrePositiveFrameConeWeight W q)
    (fun _ hT A hA ↦ ginibrePositiveFrameConeWeight_congruence W q hT A hA)]
  apply lintegral_congr
  intro x
  rw [ginibreFrameHaar_weight_eq_terminal,ginibrePositiveFrameConeWeight,
    frameMassMarkedAction_eq_tangentQuadratic_add_remainders _ _
      (ginibreFrameCloseCoordinates_increment x)]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  dsimp only
  simp only [sub_eq_add_neg,neg_mul]

end NHBandPoisson
