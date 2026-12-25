module

public import PeriodicBands.BoundedCenteredMGF
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The diagonal part of the quadratic estimate (C.17)

For independent coordinates bounded by M and a positive contraction H,
the centered diagonal quadratic form has exponential moment bounded by
exp(M^4 t^2 Tr(H)/8). The off-diagonal quadratic form is not included.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem positive_contraction_diagonal_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef) (i : ι) :
    H i i ∈ Set.Icc 0 1 := by
  have hi := hIH.diag_nonneg (i := i)
  simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hi
  exact ⟨hH.diag_nonneg, by linarith⟩

theorem positive_contraction_diagonal_sq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef) :
    (∑ i, H i i ^ 2) ≤ H.trace := by
  apply Finset.sum_le_sum
  intro i _
  change H i i ^ 2 ≤ H i i
  have hi := positive_contraction_diagonal_bounds H hH hIH i
  nlinarith [hi.1, hi.2]

def diagonalCenteredQuadratic {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) (H : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, H i i * (x i ^ 2 - ∫ y, y ^ 2 ∂μ i)

theorem diagonal_quadratic_exponential_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef) (t : ℝ) :
    Integrable (fun x => Real.exp (t * diagonalCenteredQuadratic μ H x)) (Measure.pi μ) ∧
      (∫ x, Real.exp (t * diagonalCenteredQuadratic μ H x) ∂Measure.pi μ) ≤
        Real.exp ((M ^ 4 / 8) * t ^ 2 * H.trace) := by
  have hSq (i : ι) : ∀ᵐ x ∂μ i, x ^ 2 ∈ Set.Icc 0 (M ^ 2) := by
    filter_upwards [hBound i] with x hx
    exact ⟨sq_nonneg x, by nlinarith [sq_abs x, abs_nonneg x]⟩
  have h := independent_bounded_centered_mgf μ (fun _ x => x ^ 2) (fun _ => by fun_prop)
    (fun _ => M ^ 2) (fun _ => sq_nonneg M) hSq (fun i => H i i) t
  refine ⟨h.1, h.2.trans ?_⟩
  apply Real.exp_le_exp.mpr
  have hSum : (∑ i, (M ^ 2) ^ 2 * H i i ^ 2) ≤ M ^ 4 * H.trace := by
    rw [← Finset.mul_sum]
    have hBase := mul_le_mul_of_nonneg_left (positive_contraction_diagonal_sq_sum H hH hIH) (sq_nonneg (M ^ 2))
    convert hBase using 1 <;> ring
  have hScaled := mul_le_mul_of_nonneg_left hSum (show (0 : ℝ) ≤ t ^ 2 / 8 by positivity)
  nlinarith [hScaled]

end PeriodicBands
