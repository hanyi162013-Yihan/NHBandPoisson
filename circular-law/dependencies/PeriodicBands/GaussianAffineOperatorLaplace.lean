module

public import PeriodicBands.GaussianAffineLaplaceFourier
public import PeriodicBands.RealOperatorGram

/-! # The affine Hilbert-valued Gaussian Laplace integral has a dimension-free variance-scale bound -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def gaussianOperatorEnergy (B : EuclideanSpace ℝ ι →L[ℝ] E) : ℝ :=
  ∑ i, ‖B (EuclideanSpace.basisFun ι ℝ i)‖ ^ 2

theorem gaussian_operator_energy_nonneg (B : EuclideanSpace ℝ ι →L[ℝ] E) :
    0 ≤ gaussianOperatorEnergy B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem gaussian_affine_operator_laplace_bound (B : EuclideanSpace ℝ ι →L[ℝ] E)
    (u : E) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x => Real.exp (-a * ‖u + B x‖ ^ 2)) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫ x, Real.exp (-a * ‖u + B x‖ ^ 2) ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
        (Real.sqrt (1 + 2 * a * gaussianOperatorEnergy B))⁻¹ := by
  have hInt : Integrable (fun x => Real.exp (-a * ‖u + B x‖ ^ 2)) (stdGaussian (EuclideanSpace ℝ ι)) := by
    apply (MemLp.of_bound (p := (1 : ENNReal)) (by fun_prop) 1 ?_).integrable (by norm_num)
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _))
  refine ⟨hInt, (gaussian_affine_laplace_le_centered B u ha).trans ?_⟩
  have h := (gaussian_positive_quadratic_laplace (realOperatorGram B) (real_operator_gram_posSemidef B) ha).2.2
  simpa only [real_operator_gram_energy, real_operator_gram_trace, gaussianOperatorEnergy] using h

end PeriodicBands
