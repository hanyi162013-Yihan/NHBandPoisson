module

public import NHBandPoisson.CrossoverClosedDriverRankStep

/-! The free physical paths split into the preceding channels, the
current log diagonal, and the actual real components of the free row. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology

namespace NHBandPoisson

local notation "B" => C(unitInterval,ℝ)
local notation "K[" k "]" => GinibreHermitianComponent k
local notation "H[" k "]" => (Fin k × Fin 2) → B

def crossoverFreeDriverPath (n k : ℕ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (p : CrossoverHierarchicalFrameDrivers n k) : K[k] → B :=
  crossoverFreeFrameOpenPath 1 (crossoverHierarchicalFrameDriverReadout A k p).2

theorem measurable_crossoverFreeDriverPath (n k : ℕ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Measurable (crossoverFreeDriverPath n k A) :=
  (measurable_crossoverFreeFrameOpenPath 1).comp
    (measurable_snd.comp (measurable_crossoverHierarchicalFrameDriverReadout A k))

def crossoverFreeDriverPathSplit (k : ℕ) (f : K[k+1] → B) : (K[k] → B) × (B × H[k]) :=
  let e := (crossoverFrameComponentSplit k).symm
  (fun a ↦ f (e (.inl a)),
    (f (e (.inr (.inl 0))), fun b ↦ (Real.sqrt 2)⁻¹ • f (e (.inr (.inr b)))))

theorem continuous_crossoverFreeDriverPathSplit (k : ℕ) :
    Continuous (crossoverFreeDriverPathSplit k) := by
  let e := (crossoverFrameComponentSplit k).symm
  exact (continuous_pi fun a ↦ continuous_apply (e (.inl a))).prodMk
    ((continuous_apply (e (.inr (.inl 0)))).prodMk (continuous_pi fun b ↦
      (continuous_apply (e (.inr (.inr b)))).const_smul ((Real.sqrt 2)⁻¹)))

set_option maxHeartbeats 5300000 in
theorem crossoverFreeDriverPathSplit_succ (n k : ℕ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (p : CrossoverHierarchicalFrameDrivers n (k+1)) :
    crossoverFreeDriverPathSplit k (crossoverFreeDriverPath n (k+1) A p) =
      (crossoverFreeDriverPath n k A p.1, (quadraticOpenInterpolatedPath n 1 p.2.1,
        crossoverCyclicComplexDriverPaths (euclideanCoordinateReadout (ginibreFrameFullConditionedRowSiteIndex n k) p.2.2))) := by
  let e := crossoverFrameComponentSplit k
  let y := crossoverHierarchicalFrameDriverReadout A k p.1
  let v := p.2.1
  let z := p.2.2
  have hf (a : K[k+1]) : crossoverFreeDriverPath n (k+1) A p a =
      quadraticOpenInterpolatedPath n 1 (Sum.elim (crossoverFrameGaussianComponents y.2)
        (Sum.elim (fun _ : Fin 1 ↦ v) (fun b ↦ Real.sqrt 2 • crossoverUnrestrictedShearComponents z b)) (e a)) := by
    unfold crossoverFreeDriverPath crossoverFreeFrameOpenPath
    rw [show (crossoverHierarchicalFrameDriverReadout A (k+1) p).2 =
      ginibreFrameRankAssemble y.2 v.ofLp (crossoverUnrestrictedShear z) from rfl]
    rw [crossoverFrameGaussianComponents_unrestricted_assemble]
  apply Prod.ext
  · funext a
    change crossoverFreeDriverPath n (k+1) A p (e.symm (.inl a)) = _
    rw [hf, e.apply_symm_apply]
    rfl
  · apply Prod.ext
    · change crossoverFreeDriverPath n (k+1) A p (e.symm (.inr (.inl 0))) = _
      rw [hf, e.apply_symm_apply]
      rfl
    · funext b
      change (Real.sqrt 2)⁻¹ • crossoverFreeDriverPath n (k+1) A p (e.symm (.inr (.inr b))) = _
      rw [hf, e.apply_symm_apply]
      change (Real.sqrt 2)⁻¹ • quadraticOpenInterpolatedPath n 1
          (Real.sqrt 2 • crossoverUnrestrictedShearComponents z b) =
        quadraticOpenInterpolatedPath n 1 (crossoverUnrestrictedShearComponents z b)
      rw [map_smul, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', one_smul]

theorem crossoverLogDiagonalDriver_eq_closedPath (n : ℕ)
    (v : EuclideanSpace ℝ (Fin (n+1))) :
    ringIncrementPathReadout (n+1) (1/2) ((addRingMeanEquiv n).symm v).1 =
      (1/2:ℝ) • unitIntervalBridge (quadraticOpenInterpolatedPath n 1 v) := by
  rw [unitIntervalBridge_quadraticOpenInterpolatedPath]
  ext t
  rw [ringIncrementPathReadout_apply]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, quadraticRingInterpolatedPath_apply, one_mul]
  congr 1
  have h (i : Fin (n+1)) : (((addRingMeanEquiv n).symm v).1).val i =
      v i - (∑ j, v j) / (n+1:ℝ) := by
    rw [addRingMeanEquiv_symm_fst]
    simp only [quadraticRingCenteredIncrement, Nat.cast_succ]
  simp only [h, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, quadraticRingCenteredPrefixWeight, mul_sub]
  rw [sum_quadraticRingPrefixWeight (n+1) t.property, Nat.cast_succ, ← Finset.sum_mul]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp

end NHBandPoisson
