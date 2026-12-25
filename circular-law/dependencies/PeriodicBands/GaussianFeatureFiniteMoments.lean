module

public import PeriodicBands.GaussianAffineFeatures

/-! # The actual affine Gaussian features have every finite natural Lp moment -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

theorem gaussian_affine_feature_all_nat_memLp {ι : Type*} [Fintype ι]
    (j : Option ι) (p : ℕ) :
    MemLp (gaussianAffineFeature j) (p : ℝ≥0∞) (stdGaussian (EuclideanSpace ℝ ι)) := by
  cases j with
  | none => exact memLp_const _
  | some i =>
    have hRaw := IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ ι))
      (innerSL ℝ (EuclideanSpace.basisFun ι ℝ i)) (p : ℝ≥0∞) (by simp)
    have hEq : (innerSL ℝ (EuclideanSpace.basisFun ι ℝ i) : EuclideanSpace ℝ ι → ℝ) =
        (fun x => x i) := by
      funext x
      exact EuclideanSpace.basisFun_inner ι ℝ x i
    rw [hEq] at hRaw
    exact hRaw.ofReal

end PeriodicBands
