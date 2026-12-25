module

public import NHBandPoisson.GinibreFrameTangentGaussian
public import NHBandPoisson.GinibreFrameLocalRemainder
public import NHBandPoisson.GinibreAdjacentCoordinates

/-! The local matrix remainder in Frobenius-orthonormal real coordinates. -/

@[expose] public noncomputable section

open Asymptotics Filter
open scoped Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "K" => GinibreHermitianComponent (k+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "E" => EuclideanSpace ℝ (Fin 2 × K)

def ginibreFramePairComponentMap (rankMinusOne : ℕ) :
    EuclideanSpace ℝ (Fin 2 × GinibreHermitianComponent (rankMinusOne+1)) →L[ℝ]
      (HermitianMatrixCoordinates (rankMinusOne+1) × HermitianMatrixCoordinates (rankMinusOne+1)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x ↦ (ginibreHermitianTangentOfComponents (fun p ↦ x (0,p)),
      ginibreHermitianTangentOfComponents (fun p ↦ x (1,p)))
    map_add' := by
      intro x y
      apply Prod.ext <;> apply Prod.ext
      · rfl
      · funext p
        apply Complex.ext <;>
          simp [ginibreHermitianTangentOfComponents,add_div,PiLp.add_apply]
      · rfl
      · funext p
        apply Complex.ext <;>
          simp [ginibreHermitianTangentOfComponents,add_div,PiLp.add_apply]
    map_smul' := by
      intro a x
      apply Prod.ext <;> apply Prod.ext
      · rfl
      · funext p
        apply Complex.ext <;>
          simp [ginibreHermitianTangentOfComponents,PiLp.smul_apply,smul_eq_mul,mul_div_assoc]
      · rfl
      · funext p
        apply Complex.ext <;>
          simp [ginibreHermitianTangentOfComponents,PiLp.smul_apply,smul_eq_mul,mul_div_assoc]
  }

def ginibreFrameCoordinateRemainder (q : ℝ) (z : E) : ℝ :=
  ginibreFramePairRemainder q (ginibreFramePairComponentMap k z)

theorem contDiffAt_ginibreFrameCoordinateRemainder (q : ℝ) :
    ContDiffAt ℝ ⊤ (ginibreFrameCoordinateRemainder (k:=k) q) 0 := by
  let A := ginibreFramePairComponentMap k
  have h := contDiffAt_ginibreFramePairRemainder (k:=k) q ⊤
  have hA : ContDiffAt ℝ ⊤ (ginibreFramePairRemainder (k:=k) q) (A 0) := by rwa [map_zero]
  exact hA.comp 0 A.contDiff.contDiffAt

theorem isBigO_ginibreFrameCoordinateRemainder {q : ℝ} (hq : 0≤q) (hq' : q≤1) :
    ginibreFrameCoordinateRemainder (k:=k) q =O[𝓝 (0:E)] (fun x ↦ ‖x‖^3) := by
  let A := ginibreFramePairComponentMap k
  have hA : Tendsto A (𝓝 (0:E)) (𝓝 (0:X×X)) := by
    rw [← A.map_zero]
    exact A.continuous.tendsto 0
  refine ((isBigO_ginibreFramePairRemainder (k:=k) hq hq').comp_tendsto hA).trans ?_
  apply IsBigO.of_bound (‖A‖^3)
  filter_upwards with x
  simp only [Function.comp_apply,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 3).trans_eq (mul_pow _ _ _)

theorem ginibreFramePairComponentMap_adjacent {J : Type*} [Fintype J]
    (e : Equiv.Perm J) (i : J) (z : EuclideanSpace ℝ (J × K)) :
    ginibreFramePairComponentMap k (ginibreAdjacentCoordinateMap e i z) =
      (ginibreHermitianTangentOfComponents (fun p ↦ z (i,p)),
        ginibreHermitianTangentOfComponents (fun p ↦ z (e.symm i,p))) := by
  change (ginibreHermitianTangentOfComponents (fun p ↦ ginibreAdjacentCoordinateMap e i z (0,p)),
    ginibreHermitianTangentOfComponents (fun p ↦ ginibreAdjacentCoordinateMap e i z (1,p)))=_
  simp [ginibreAdjacentCoordinateMap,gaussianCoordinateMap_apply,ginibreAdjacentCoordinateIndex]

end NHBandPoisson
