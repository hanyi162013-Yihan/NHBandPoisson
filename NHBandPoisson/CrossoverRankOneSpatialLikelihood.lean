module

public import NHBandPoisson.CrossoverRankOneSpatialShift
public import NHBandPoisson.CircularGaussianShiftLikelihood

/-! Exact likelihood reweighting of the shifted independent Schur
coordinates and the resulting finite spatial pin regression law. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k:=k) S)
local notation "Y" => SchurFlagSplitRows S q
local notation "J[" i "]" => (Fin k ⊕ SchurFlagFreeLabel S q i)

def schurFlagRegressionShiftLikelihood (σ : ℝ≥0) (y x : Y) : ℝ≥0∞ :=
  ∏ i : R, ∏ j : J[i], circularGaussianShiftLikelihood σ (y i j) (x i j)

theorem measurable_schurFlagRegressionShiftLikelihood (σ : ℝ≥0) (y : Y) :
    Measurable (schurFlagRegressionShiftLikelihood S q σ y) := by
  unfold schurFlagRegressionShiftLikelihood
  apply Finset.measurable_fun_prod
  intro i _
  apply Finset.measurable_fun_prod
  intro j _
  exact (measurable_circularGaussianShiftLikelihood σ (y i j)).comp
    ((measurable_pi_apply j).comp (measurable_pi_apply i))

theorem map_schurFlagRegressionSampleLaw_sub_eq_withDensity {σ : ℝ≥0}
    (hσ : 0 < σ) (y : Y) :
    (schurFlagRegressionSampleLaw S q σ).map (fun x : Y ↦ x-y) =
      (schurFlagRegressionSampleLaw S q σ).withDensity (schurFlagRegressionShiftLikelihood S q σ y) := by
  let μ (i : R) := Measure.pi (fun _ : J[i] ↦ circularGaussian σ)
  let f (i : R) (x : J[i]→ℂ) := ∏ j : J[i], circularGaussianShiftLikelihood σ (y i j) (x j)
  have hf (i : R) : Measurable (f i) := Finset.measurable_fun_prod _ fun j _ ↦
    (measurable_circularGaussianShiftLikelihood σ (y i j)).comp (measurable_pi_apply j)
  have hMap (i : R) : (μ i).map (fun x ↦ x-y i)=(μ i).withDensity (f i) :=
    map_pi_circularGaussian_sub_eq_withDensity hσ (y i)
  let (i : R) : IsProbabilityMeasure (μ i) := by unfold μ; infer_instance
  let (i : R) : IsFiniteMeasure ((μ i).withDensity (f i)) := by
    rw [← hMap i]
    infer_instance
  change (Measure.pi μ).map (fun x : Y ↦ x-y) =
    (Measure.pi μ).withDensity (fun x : Y ↦ ∏ i, f i (x i))
  rw [pi_withDensity_coordinate_product μ f hf]
  let g (i : R) (x : J[i]→ℂ) := x-y i
  have hg (i : R) : MeasurePreserving (g i) (μ i) ((μ i).withDensity (f i)) :=
    ⟨measurable_id.sub measurable_const, hMap i⟩
  exact (measurePreserving_pi μ (fun i ↦ (μ i).withDensity (f i)) hg).map_eq

end NHBandPoisson
