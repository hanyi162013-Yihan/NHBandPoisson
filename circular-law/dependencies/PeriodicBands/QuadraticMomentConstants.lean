module

public import PeriodicBands.BoundedQuadraticMGF

/-! # Uniform constants and the actual quadratic form in (C.17) -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def quadraticMomentRadius (M : ℝ) : ℝ := 1 / (16 * (M ^ 2 + 1))

theorem quadraticMomentRadius_pos (M : ℝ) : 0 < quadraticMomentRadius M := by
  dsimp only [quadraticMomentRadius]
  positivity

theorem quadraticMomentRadius_admissible (M t : ℝ) (ht : |t| ≤ quadraticMomentRadius M) :
    32 * M ^ 4 * t ^ 2 ≤ 1 / 4 := by
  have hDen : 0 < 16 * (M ^ 2 + 1) := by positivity
  have hScale : |t| * (16 * (M ^ 2 + 1)) ≤ 1 := (le_div_iff₀ hDen).mp ht
  have hMt : M ^ 2 * |t| ≤ 1 / 16 := by nlinarith [abs_nonneg t]
  have hSq : (M ^ 2 * |t|) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg (sq_nonneg M) (abs_nonneg t)) (by norm_num)).mpr hMt
  simp only [mul_pow, sq_abs] at hSq
  nlinarith

theorem centeredMatrixQuadratic_dotProduct {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) (H : Matrix ι ι ℝ) (x : ι → ℝ) :
    centeredMatrixQuadratic μ H x = x ⬝ᵥ (H *ᵥ x) - ∑ i, (∫ y, y ^ 2 ∂μ i) * H i i := by
  simp only [centeredMatrixQuadratic, dotProduct, Matrix.mulVec, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem bounded_quadratic_moment_uniform_constants {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (hMean : ∀ i, (∫ x, x ∂μ i) = 0)
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef)
    (t : ℝ) (ht : |t| ≤ quadraticMomentRadius M) :
    Integrable (fun x : ι → ℝ => Real.exp (t *
      (x ⬝ᵥ (H *ᵥ x) - ∑ i, (∫ y, y ^ 2 ∂μ i) * H i i))) (Measure.pi μ) ∧
    (∫ x : ι → ℝ, Real.exp (t *
      (x ⬝ᵥ (H *ᵥ x) - ∑ i, (∫ y, y ^ 2 ∂μ i) * H i i)) ∂Measure.pi μ) ≤
      Real.exp (128 * M ^ 4 * t ^ 2 * H.trace) := by
  simpa only [centeredMatrixQuadratic_dotProduct] using
    bounded_centered_quadratic_exponential_bound μ hM hBound hMean H hH hIH t
      (quadraticMomentRadius_admissible M t ht)

end PeriodicBands
