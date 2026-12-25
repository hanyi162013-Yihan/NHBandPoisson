module

public import NHBandPoisson.CrossoverAdjacentFrameGaussianLaw
public import NHBandPoisson.CrossoverUnrestrictedFrameComponents
public import NHBandPoisson.CrossoverFrameQuarticMultilinear
public import NHBandPoisson.GinibreFramePairComponents

/-! The local quartic action is a continuous family of multilinear
forms in the two adjacent Gaussian coordinate vectors. -/

@[expose] public noncomputable section

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k + 1)
local notation "E[" k "]" => EuclideanSpace ℝ (K[k] × Fin 2)
local notation "X[" k "]" => HermitianMatrixCoordinates (k + 1)

def crossoverAdjacentPairFrameMap (k : ℕ) : E[k] →L[ℝ] X[k] × X[k] :=
  (ginibreFramePairComponentMap k).comp (euclideanCoordinateReadout (Equiv.prodComm (Fin 2) K[k]))

theorem crossoverAdjacentPairFrameMap_readout {k L : ℕ}
    (x : Fin L → X[k]) (i : Fin L) :
    crossoverAdjacentPairFrameMap k
      (crossoverAdjacentFrameGaussianReadout i (crossoverFrameGaussianComponents x)) =
      (x i, x ((finRotate L).symm i)) := by
  unfold crossoverAdjacentPairFrameMap
  change (ginibreHermitianTangentOfComponents (fun p ↦ ginibreHermitianTangentComponent
      (x (crossoverFrameAdjacentSite i 0)) p),
    ginibreHermitianTangentOfComponents (fun p ↦ ginibreHermitianTangentComponent
      (x (crossoverFrameAdjacentSite i 1)) p)) = _
  simp [crossoverFrameAdjacentSite, ginibreHermitianTangentOfComponents_component]

def crossoverAdjacentGaussianQuartic (k : ℕ) (q : ℝ) : E[k] [×4]→L[ℝ] ℝ :=
  (crossoverFrameQuarticMultilinear k q).compContinuousLinearMap
    (fun _ ↦ crossoverAdjacentPairFrameMap k)

theorem continuous_crossoverAdjacentGaussianQuartic (k : ℕ) :
    Continuous (crossoverAdjacentGaussianQuartic k) := by
  let T := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin 4 ↦ crossoverAdjacentPairFrameMap k)
  have h : Continuous (crossoverFrameQuarticMultilinear k) := by
    unfold crossoverFrameQuarticMultilinear
    fun_prop
  exact T.continuous.comp h

theorem crossoverAdjacentGaussianQuartic_readout {k L : ℕ} (q : ℝ)
    (x : Fin L → X[k]) (i : Fin L) :
    crossoverAdjacentGaussianQuartic k q
      (fun _ ↦ crossoverAdjacentFrameGaussianReadout i (crossoverFrameGaussianComponents x)) =
      ((crossoverFrameChartActionPolynomial q (x ((finRotate L).symm i)) (x i)).coeff 4).trace.re := by
  change crossoverFrameQuarticMultilinear k q
    (fun _ ↦ crossoverAdjacentPairFrameMap k
      (crossoverAdjacentFrameGaussianReadout i (crossoverFrameGaussianComponents x))) = _
  rw [crossoverAdjacentPairFrameMap_readout, crossoverFrameQuarticMultilinear_eq_coefficient]

end NHBandPoisson
