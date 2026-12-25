module

public import NHBandPoisson.DistinctBlockOrderedRowsLimit
public import NHBandPoisson.UnitExponentialThresholdBernoulli

/-! Under the independent row limit, distinct row and line coordinates
give independent Bernoulli thresholds, independently of the geometry. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem map_independentUnitExponentialRowsLaw_thresholds_eq_pi
    {k : ℕ} (r : Fin k → ℕ) (i : Fin k → I) (h : Injective (fun j ↦ (r j, i j))) (t : Fin k → ℝ) :
    (independentUnitExponentialRowsLaw I).map (orderedEigenlineRowThresholds r i t) =
      Measure.pi (fun j ↦ bernoulliMeasure true false (unitExponentialThresholdParameter (t j))) := by
  let f (j : Fin k) := (r j, i j)
  let c := MeasurableEquiv.curry ℕ I ℝ
  let S (x : ℕ × I → ℝ) (j : Fin k) := x (f j)
  let T (x : Fin k → ℝ) (j : Fin k) := decide (t j < x j)
  have hS : Measurable S := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (f j)
  have hT : Measurable T := measurable_pi_iff.mpr fun j ↦
    (measurable_unitExponentialThreshold (t j)).comp (measurable_pi_apply j)
  let ν := Measure.infinitePi (fun _ : ℕ × I ↦ expMeasure 1)
  have hC : ν.map c = independentUnitExponentialRowsLaw I := by
    simpa only [independentUnitExponentialRowsLaw, independentUnitExponentialRowLaw, Measure.infinitePi_eq_pi]
      using (Measure.infinitePi_map_curry (ι := ℕ) (κ := I) (X := ℝ) (μ := fun _ _ ↦ expMeasure 1))
  have hR : ν.map S = Measure.pi (fun _ : Fin k ↦ expMeasure 1) := by
    change (Measure.infinitePi (fun _ : ℕ × I ↦ expMeasure 1)).map (fun x j ↦ x (f j)) = _
    rw [Measure.map_infinitePi_infinitePi_of_inj h, Measure.infinitePi_eq_pi]
  rw [← hC, Measure.map_map (measurable_orderedEigenlineRowThresholds r i t) c.measurable]
  change ν.map (T ∘ S) = _
  rw [← Measure.map_map hT hS, hR]
  exact (measurePreserving_pi _ _ fun j ↦ ⟨measurable_unitExponentialThreshold (t j),
    map_unitExp_threshold_eq_bernoulli (t j)⟩).map_eq

theorem map_independentEigenlineRowThresholdLabel_eq_product
    {X K : Type*} [MeasurableSpace X] [MeasurableSpace K] (Q : ProbabilityMeasure X)
    {c : X → K} (hc : Measurable c)
    {k : ℕ} (r : Fin k → ℕ) (i : Fin k → I) (h : Injective (fun j ↦ (r j, i j))) (t : Fin k → ℝ) :
    (independentUnitExponentialRowsWithGeometryLaw (I := I) Q : Measure (X × (ℕ → I → ℝ))).map
        (eigenlineRowThresholdLabel c r i t) =
      ((Q : Measure X).map c).prod
        (Measure.pi (fun j ↦ bernoulliMeasure true false (unitExponentialThresholdParameter (t j)))) := by
  let T := orderedEigenlineRowThresholds r i t
  have hT : Measurable T := measurable_orderedEigenlineRowThresholds r i t
  change ((Q : Measure X).prod (independentUnitExponentialRowsLaw I)).map (Prod.map c T) = _
  rw [← Measure.map_prod_map _ _ hc hT, map_independentUnitExponentialRowsLaw_thresholds_eq_pi r i h t]

end NHBandPoisson
