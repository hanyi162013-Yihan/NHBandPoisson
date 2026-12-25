module

public import NHBandPoisson.PoissonColumnLayer
public import NHBandPoisson.PoissonColumnEndTail

/-! Tail transfer at an arbitrary truncation level for an endpoint
map and the completed column ratios. All integrals are over the
original open matrix law. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- The positive part of the excess over any level u is controlled by
the corresponding positive parts of the column ratios. -/
theorem poisson_column_end_excess (hw : 0 < W) (hn : 2 ≤ n) (k : Fin n) (w : ℂ)
    (b : Fin 2) {u : ℝ} (hu : 0 ≤ u) :
    let μ := openMatrixLaw W n
    ENNReal.ofReal ((W:ℝ)/1024) *
      (∫⁻ X, ENNReal.ofReal (revisedCoreHS W (revisedCoreEndMap hn k w b X) - u) ∂μ) ≤
      ∑ i : Site W 2, ∫⁻ X, ENNReal.ofReal (1048576 *
        revisedCoreWindowQuot (revisedCoreEnds W hn i) k (revisedCoreCompletion w X) - u) ∂μ := by
  intro μ
  let f := fun X : BandMatrix W n ↦ revisedCoreHS W (revisedCoreEndMap hn k w b X)
  let g (i : Site W 2) (X : BandMatrix W n) := 1048576 *
    revisedCoreWindowQuot (revisedCoreEnds W hn i) k (revisedCoreCompletion w X)
  have hf : Measurable f :=
    (measurable_matrixSquareMass.comp (measurable_revisedCoreEndMap W hn k w b)).sqrt.div_const _
  have hg (i : Site W 2) : Measurable (g i) :=
    ((measurable_revisedCoreWindowQuot _ _).comp (measurable_revisedCoreCompletion W n w)).const_mul _
  exact poisson_column_layer_shift μ hf hg hu fun t ht ↦
    poisson_column_end_tail hw hn k w b (add_pos_of_pos_of_nonneg ht hu)

end NHBandPoisson

