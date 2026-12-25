module

public import NHBandPoisson.GinibreFrameClosedLikelihood
public import NHBandPoisson.GinibreFrameSmoothClosedLikelihood

/-! The smooth likelihood equals the true likelihood whenever all
exact closed increments lie inside the clipping box. -/

@[expose] public noncomputable section

open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "K" => GinibreHermitianComponent (k+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "U" => (K → RingIncrements (n+1))

theorem ginibreFrameFieldClippedRemainder_eq_sum {ε q : ℝ} (x : I → X)
    (hBox : ∀ i p, |ginibreHermitianTangentComponent (x i) p|≤ε) :
    ginibreFrameFieldClippedRemainder ε q x =
      ∑ i, ginibreFramePairRemainder q (x i,x ((finRotate (n+1)).symm i)) := by
  unfold ginibreFrameFieldClippedRemainder ginibreAdjacentSum
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.comp_apply,ginibreEuclideanClip_eq]
  · rw [ginibreFrameCoordinateRemainder,ginibreFramePairComponentMap_adjacent]
    simp only [ginibreFrameFieldCoordinates,WithLp.ofLp_toLp,ginibreHermitianTangentOfComponents_component]
  · intro p
    simp only [ginibreAdjacentCoordinateMap,gaussianCoordinateMap_apply,ginibreFrameFieldCoordinates]
    exact hBox _ _

theorem ginibreFrameClosedLikelihood_eq_smooth_of_box (W : ℕ) {ε q : ℝ} (x : U)
    (hBox : ∀ i p, |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField x i) p|≤ε) :
    ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates x) =
      ENNReal.ofReal (ginibreFrameSmoothClosedLikelihood ε q W x) := by
  rw [ginibreFrameClosedLikelihood_eq_exp,ginibreFrameSmoothClosedLikelihood]
  dsimp only
  have hV := @ginibreFrameFieldClippedRemainder_eq_sum k n ε q (ginibreFrameClosedTangentField x) hBox
  rw [hV,ginibreFrameAdditiveCloseCoordinates_tangent,ginibreFrameSuccessiveClosure_jacobian_eq_diagonal]
  rw [ENNReal.ofReal_mul (ginibreFrameDiagonalJacobian_pos _).le]
  rfl

end NHBandPoisson
