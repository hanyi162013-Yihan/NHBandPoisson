module

public import NHBandPoisson.RegressionMoments
public import NHBandPoisson.UnitExponentialMaximumConcentration
public import NHBandPoisson.GaussianRadial

/-! Entries of a single complex Gaussian column Gram matrix have finite
second moment and mean equal to the corresponding identity entry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def circularGramProduct (i j : I) (z : I → ℂ) : ℂ :=
  z i * conj (z j)

theorem continuous_circularGramProduct (i j : I) : Continuous (circularGramProduct i j) :=
  (continuous_apply i).mul (Complex.continuous_conj.comp (continuous_apply j))

theorem memLp_circularGaussian_half_norm_sq_two :
    MemLp (fun z : ℂ ↦ ‖z‖ ^ 2) 2 (circularGaussian (1 / 2)) := by
  have hP : MeasurePreserving (fun z : ℂ ↦ ‖z‖ ^ 2) (circularGaussian (1 / 2)) (expMeasure 1) :=
    ⟨(continuous_norm.pow 2).measurable, by simpa using circularGaussian_map_norm_sq (σ := 1 / 2) (by norm_num)⟩
  exact memLp_unitExp_two.comp_measurePreserving hP

theorem memLp_circularGramProduct_two (i j : I) :
    MemLp (circularGramProduct i j) 2 (Measure.pi (fun _ : I ↦ circularGaussian (1 / 2))) := by
  let μ (k : I) := circularGaussian (1 / 2)
  have hN (k : I) : MemLp (fun z : I → ℂ ↦ ‖z k‖ ^ 2) 2 (Measure.pi μ) :=
    memLp_circularGaussian_half_norm_sq_two.comp_measurePreserving (measurePreserving_eval μ k)
  have hBound := ((hN i).add (hN j)).const_mul (1 / 2)
  apply hBound.mono' (continuous_circularGramProduct i j).measurable.aestronglyMeasurable
  apply ae_of_all
  intro z
  change ‖z i * conj (z j)‖ ≤ (1 / 2 : ℝ) * (‖z i‖ ^ 2 + ‖z j‖ ^ 2)
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖z i‖ - ‖z j‖)]

theorem integral_circularGramProduct (i j : I) :
    (∫ z, circularGramProduct i j z ∂Measure.pi (fun _ : I ↦ circularGaussian (1 / 2))) = (1 : Matrix I I ℂ) i j := by
  unfold circularGramProduct
  rw [integral_circularGaussian_eval_mul_conj]
  by_cases h : i = j <;> simp [Matrix.one_apply, h, NNReal.coe_div]

end NHBandPoisson
