module

public import NHBandPoisson.CrossoverCyclicComplexDriverLimit
public import NHBandPoisson.CrossoverConditionedShearCoupling

/-! The unrestricted last-row Gaussian splits into independent real
cyclic fields with the expected factor of two in the variance. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker ComplexOrder

namespace NHBandPoisson

local notation "I[" k "]" => Fin k × Fin 2
local notation "J[" n "]" => Fin (n + 1)
local notation "Z[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)

def crossoverUnrestrictedShearComponents {k n : ℕ} (z : Z[k,n]) (b : I[k]) :
    EuclideanSpace ℝ J[n] :=
  euclideanCoordinateReadout (fun i ↦ ginibreFrameFullConditionedRowSiteIndex n k (i, b)) z

theorem continuous_crossoverUnrestrictedShearComponents (k n : ℕ) :
    Continuous (crossoverUnrestrictedShearComponents (k := k) (n := n)) :=
  continuous_pi fun _ ↦ (euclideanCoordinateReadout _).continuous

set_option maxHeartbeats 5300000 in
theorem map_crossoverUnrestrictedShearComponents_eq_pi
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hBulk : q ≤ 1 - δ) (hW : 0 < W)
    (k n : ℕ) :
    (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k)
        (ginibreCyclicComplexRowCovariance n q W))).map crossoverUnrestrictedShearComponents =
      Measure.pi (fun _ : I[k] ↦ quadraticRingReferenceGaussian q (2 * W) (n + 1)) := by
  let K := ginibreCyclicComplexRowCovariance n q W
  let S := ginibreFrameReindexedRowCovariance (k := k) K
  let M := gaussianProperComplexRealCovariance S
  let A : Matrix J[n] J[n] ℝ := (2 * W)⁻¹ • (flatScorePrecision q (n + 1))⁻¹
  let e (p : I[k] × J[n]) := ginibreFrameFullConditionedRowSiteIndex n k (p.2, p.1)
  let T := euclideanCoordinateReadout e
  have hδ' : δ ≤ 1 := by linarith only [hq, hBulk]
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hS : S.PosSemidef := (hK.kronecker Matrix.PosDef.one).posSemidef.submatrix _
  have hA : A.PosSemidef :=
    (posDef_flatScorePrecision hq hδ hδ' hBulk _).inv.posSemidef.smul (by positivity)
  let D : I[k] → GaussianCovarianceCone J[n] := fun _ ↦ ⟨A, hA⟩
  have hBlock : M.submatrix e e = (rankBlockCovariance D).val := by
    ext p r
    have h := crossoverCyclicProperComplexDriverCovariance_apply k n (W := W) hq hδ hBulk
      (p.2, p.1) (r.2, r.1)
    change crossoverCyclicProperComplexDriverCovariance k n q W (p.2, p.1) (r.2, r.1) =
      (rankBlockCovariance D).val p r at h
    have hIdx (u : I[k] × J[n]) :
        ginibreFrameGaussianRowIndex n k (e u).1 = (u.2, u.1.1) := by
      simp [e, ginibreFrameFullConditionedRowSiteIndex]
    have hPart (u : I[k] × J[n]) : (e u).2 = u.1.2 := rfl
    have he : M.submatrix e e p r =
        crossoverCyclicProperComplexDriverCovariance k n q W (p.2, p.1) (r.2, r.1) := by
      simp only [M, S, crossoverCyclicProperComplexDriverCovariance, ginibreFrameReindexedRowCovariance,
        Matrix.submatrix_apply, gaussianProperComplexRealCovariance, Matrix.smul_apply,
        gaussianComplexMatrixRealification, hIdx, hPart, Equiv.prodAssoc_symm_apply, K]
    exact he.trans h
  have hMap := (measurePreserving_euclideanCoordinateReadout_multivariateGaussian e 0
    (posSemidef_gaussianProperComplexRealCovariance hS)).map_eq
  rw [map_zero, hBlock] at hMap
  have hCompose : crossoverUnrestrictedShearComponents (k := k) (n := n) =
      splitGaussianRanks (G := I[k]) (I := J[n]) ∘ T := by
    funext z b
    rfl
  rw [hCompose, ← Measure.map_map continuous_splitGaussianRanks.measurable T.continuous.measurable]
  change ((multivariateGaussian (0 : Z[k,n]) M).map T).map _ = _
  rw [hMap, (measurePreserving_splitGaussianRanks D).map_eq]
  rfl

end NHBandPoisson
