module

public import NHBandPoisson.CrossoverDriverWickActionFreePathLimit
public import NHBandPoisson.CrossoverDriverReturnWeightedReadout
public import NHBandPoisson.CrossoverQuadraticRankReadout

/-! Every closed log diagonal is the endpoint-centered free path.
The formula holds on the original recursive sampling space. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology NNReal

namespace NHBandPoisson

theorem unitIntervalBridge_quadraticOpenInterpolatedPath (n : ℕ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin (n+1))) :
    unitIntervalBridge (quadraticOpenInterpolatedPath n s x) =
      quadraticRingInterpolatedPath (n+1) s x := by
  have h (i : Fin (n+1)) : quadraticRingPrefixWeight (n+1) 1 i = 1 := by
    have hi : (i.val:ℝ) + 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast i.isLt
    change min 1 (max 0 (((n+1:ℕ):ℝ) * 1 - i.val)) = 1
    rw [mul_one,min_eq_left]
    exact (by linarith : 1 ≤ ((n+1:ℕ):ℝ)-(i.val:ℝ)).trans (le_max_right _ _)
  ext t
  rw [unitIntervalBridge_apply, quadraticOpenInterpolatedPath_apply, quadraticOpenInterpolatedPath_apply,
    quadraticRingInterpolatedPath_apply]
  change s * (∑ i, x i * quadraticRingPrefixWeight (n+1) t i) -
    (t:ℝ) * (s * (∑ i, x i * quadraticRingPrefixWeight (n+1) (1:ℝ) i)) = _
  simp only [h, mul_one, quadraticRingCenteredPrefixWeight, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

def crossoverClosedDriverStatePath {n k : ℕ} (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (p : CrossoverHierarchicalFrameDrivers n k) :=
  crossoverClosedTangentStatePath k n ((ginibreFrameQuadraticReadoutEquiv k n).symm
    (crossoverClosedDriverFrame K p))

theorem measurable_crossoverClosedDriverStatePath {n k : ℕ} (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Measurable (crossoverClosedDriverStatePath (k := k) K) :=
  (measurable_crossoverClosedTangentStatePath k n).comp
    ((ginibreFrameQuadraticReadoutEquiv k n).symm.measurable.comp
      (measurable_fst.comp (measurable_crossoverHierarchicalFrameDriverReadout K k)))

set_option maxHeartbeats 5000000 in
theorem crossoverClosedDriverStatePath_logDiag {n k : ℕ} (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (p : CrossoverHierarchicalFrameDrivers n (k+1)) (b : Fin (k+1)) :
    let f := crossoverFreeFrameOpenPath 1 (crossoverHierarchicalFrameDriverReadout K (k+1) p).2 (.inl b)
    ∀ t, (crossoverClosedDriverStatePath K p).1 t b = ((1/2:ℝ) • unitIntervalBridge f) t := by
  intro f t
  let a := crossoverHierarchicalFrameDriverReadout K (k+1) p
  let e := ginibreFrameQuadraticReadoutEquiv (k+1) n
  let x := e.symm a.1
  let v (i : Fin (n+1)) := (a.2 i).1 b
  have hv (i : Fin n) : (x (.inl b)).val i.castSucc = v i.castSucc - (∑ j, v j) / (n+1:ℝ) := by
    have h := congrArg (fun y : Fin n → HermitianMatrixCoordinates (k+1) ↦ (y i).1 b) (e.apply_symm_apply a.1)
    change ((ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameTangentFreeCoordinates x)).1 i).1 b =
      (a.1 i).1 b at h
    rw [ginibreFrameSuccessiveClosure_diag] at h
    have hV : (ginibreFrameTangentFreeCoordinates x i).1 b = (x (.inl b)).val i.castSucc :=
      ginibreHermitianTangentComponent_tangentField x (.inl b) i.castSucc
    rw [hV] at h
    rw [h]
    have hClosed := crossoverDriverClosedDiagonal_eq_sub_mean K (k+1) p i.castSucc b
    change (ginibreFrameCloseCoordinates a.1 i.castSucc).1 b = _ at hClosed
    rw [ginibreFrameCloseCoordinates, Fin.snoc_castSucc] at hClosed
    simpa only [a, v, crossoverFrameSubtractDiagonalMean, Nat.cast_succ] using hClosed
  let z := WithLp.toLp 2 v
  let c := ((addRingMeanEquiv n).symm z).1
  have hc (i : Fin (n+1)) : c.val i = v i - (∑ j, v j) / (n+1:ℝ) := by
    change (((addRingMeanEquiv n).symm z).1).val i = _
    simp only [addRingMeanEquiv_symm_fst, quadraticRingCenteredIncrement, Nat.cast_succ]
    rfl
  have hx : x (.inl b) = c := by
    apply injective_ringFreeIncrements
    funext i
    exact (hv i).trans (hc i.castSucc).symm
  change ringIncrementPathReadout (n+1) (1/2) (x (.inl b)) t = _
  rw [hx, ringIncrementPathReadout_apply]
  change (1/2:ℝ) * (∑ i, c.val i * quadraticRingPrefixWeight (n+1) t i) =
    ((1/2:ℝ) • unitIntervalBridge (quadraticOpenInterpolatedPath n 1 z)) t
  rw [unitIntervalBridge_quadraticOpenInterpolatedPath]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, quadraticRingInterpolatedPath_apply, one_mul]
  congr 1
  simp only [hc, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, quadraticRingCenteredPrefixWeight, mul_sub]
  rw [sum_quadraticRingPrefixWeight (n+1) t.property]
  simp only [z, ← Finset.sum_mul]
  change (∑ i, v i * quadraticRingPrefixWeight (n+1) t i) - (∑ j, v j) / (n+1:ℝ) * (((n+1:ℕ):ℝ) * t) =
    (∑ i, v i * quadraticRingPrefixWeight (n+1) t i) - (∑ j, v j) * (t:ℝ)
  push_cast
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem crossoverDriverReturnWeight_rankOne (n : ℕ) (q W : ℝ)
    (p : CrossoverHierarchicalFrameDrivers n 1) :
    crossoverDriverReturnWeight n 1 q W p = 1 := by
  unfold crossoverDriverReturnWeight
  simp only [ginibreFrameHierarchicalDensity, one_mul, ginibreRowConstraintDensityRatio,
    Fintype.card_fin, pow_zero, Matrix.det_isEmpty, Complex.one_re, div_one, ENNReal.ofReal_one, ENNReal.toReal_one]

end NHBandPoisson
