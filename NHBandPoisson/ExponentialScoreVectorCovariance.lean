module

public import NHBandPoisson.UnitExponentialMaximumConcentration
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Projection moments and the covariance matrix of a finite family
of centered exponential scores. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace NHBandPoisson

variable {I : Type*}

def exponentialScoreCovariance (f : I → ℝ → ℝ) : Matrix I I ℝ :=
  fun i j ↦ ∫ x, f i x * f j x ∂expMeasure 1

variable [Fintype I]

def exponentialScoreProjection (f : I → ℝ → ℝ) (v : I → ℝ) (x : ℝ) : ℝ :=
  ∑ i, v i * f i x

theorem continuous_exponentialScoreProjection {f : I → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) (v : I → ℝ) : Continuous (exponentialScoreProjection f v) :=
  continuous_finsetSum _ fun i _ ↦ (hf i).const_mul _

theorem memLp_exponentialScoreProjection_two {f : I → ℝ → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (expMeasure 1)) (v : I → ℝ) :
    MemLp (exponentialScoreProjection f v) 2 (expMeasure 1) :=
  memLp_finsetSum _ fun i _ ↦ (hf i).const_mul (v i)

theorem integral_exponentialScoreProjection {f : I → ℝ → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (expMeasure 1))
    (hMean : ∀ i, (∫ x, f i x ∂expMeasure 1) = 0) (v : I → ℝ) :
    (∫ x, exponentialScoreProjection f v x ∂expMeasure 1) = 0 := by
  unfold exponentialScoreProjection
  rw [integral_finsetSum _ (fun i _ ↦ ((hf i).integrable (by norm_num)).const_mul (v i))]
  simp_rw [integral_const_mul, hMean, mul_zero, Finset.sum_const_zero]

theorem integral_exponentialScoreProjection_sq {f : I → ℝ → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (expMeasure 1)) (v : I → ℝ) :
    (∫ x, exponentialScoreProjection f v x ^ 2 ∂expMeasure 1) =
      v ⬝ᵥ exponentialScoreCovariance f *ᵥ v := by
  let F (i j : I) (x : ℝ) := (v i * v j) * (f i x * f j x)
  have hF (i j : I) : Integrable (F i j) (expMeasure 1) :=
    ((hf i).integrable_mul (hf j)).const_mul (v i * v j)
  have hEq (x : ℝ) : exponentialScoreProjection f v x ^ 2 = ∑ i, ∑ j, F i j x := by
    rw [exponentialScoreProjection, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [F]
    ring
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hF i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hF _ j)]
  dsimp [F]
  simp_rw [integral_const_mul]
  unfold dotProduct Matrix.mulVec
  simp_rw [dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold exponentialScoreCovariance
  ring

theorem posSemidef_exponentialScoreCovariance {f : I → ℝ → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (expMeasure 1)) : (exponentialScoreCovariance f).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.ext
    intro i j
    simpa only [Matrix.conjTranspose_apply, star_trivial, exponentialScoreCovariance, mul_comm (f j _) (f i _)]
  · intro v
    rw [star_trivial, ← integral_exponentialScoreProjection_sq hf]
    exact integral_nonneg fun x ↦ sq_nonneg _

end NHBandPoisson
