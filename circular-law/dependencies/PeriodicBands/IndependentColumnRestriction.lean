module

public import PeriodicBands.OriginalScaledRowMinor
public import PeriodicBands.OriginalCoordinateSelection
public import Mathlib.Probability.ProductMeasure

/-! # Restricting nonidentical independent labels to a fixed column support -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem independent_row_column_restriction_measurePreserving {n w k : ℕ}
    (μ : Fin n → Fin w → Measure ℝ) [∀ i j, IsProbabilityMeasure (μ i j)]
    (c : Fin k → Fin w) (hc : Function.Injective c) :
    MeasurePreserving (fun x : Fin n → Fin w → ℝ => fun i j => x i (c j))
      (Measure.pi (fun i => Measure.pi (μ i)))
      (Measure.pi (fun i => Measure.pi (fun j => μ i (c j)))) :=
  measurePreserving_pi _ _ (fun i => independent_coordinate_restriction_measurePreserving (μ i) c hc)

theorem FixedEntryConcentration.original_fixed_support_minor_exponential
    {F : Type*} {laws : F → RealEntryLaw} {ell δ p : ℝ}
    (hSmall : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1)
    {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (tags : ℕ → Fin w → F)
    (θ : ℕ → Fin w → ℝ) (hθ : ∀ n j, ell ≤ θ n j) (D : ℕ → Fin w → ℂ) (m : ℕ)
    (c : Fin k → Fin w) (hc : Function.Injective c) :
    (Measure.pi (fun i : Fin (k + m) => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | ¬HasLargeRowMinor (δ / ((k : ℝ) * Real.sqrt w))
        (fun i j => ((θ i.val (c j) * x i (c j) / Real.sqrt w : ℝ) : ℂ) + D i.val (c j))} ≤
      Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
        Real.exp (-Real.log (greedyExponentialParameter p) * m) := by
  let E : Set (Fin (k + m) → Fin k → ℝ) := {x | ¬HasLargeRowMinor (δ / ((k : ℝ) * Real.sqrt w))
    (fun i j => ((θ i.val (c j) * x i j / Real.sqrt w : ℝ) : ℂ) + D i.val (c j))}
  have hMatrix : Continuous (fun x : Fin (k + m) → Fin k → ℝ =>
      (fun i j => ((θ i.val (c j) * x i j / Real.sqrt w : ℝ) : ℂ) + D i.val (c j) :
        Matrix (Fin (k + m)) (Fin k) ℂ)) := by fun_prop
  have hE : MeasurableSet E := hMatrix.measurable
    (hasLargeRowMinor_measurableSet (δ / ((k : ℝ) * Real.sqrt w))).compl
  have hMP := independent_row_column_restriction_measurePreserving
    (fun i : Fin (k + m) => fun j => (laws (tags i.val j)).law) c hc
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  rw [show {x : Fin (k + m) → Fin w → ℝ | ¬HasLargeRowMinor (δ / ((k : ℝ) * Real.sqrt w))
        (fun i j => ((θ i.val (c j) * x i (c j) / Real.sqrt w : ℝ) : ℂ) + D i.val (c j))} =
      (fun x : Fin (k + m) → Fin w → ℝ => fun i j => x i (c j)) ⁻¹' E from rfl]
  change _ ≤ _
  rw [show (Measure.pi (fun i : Fin (k + m) => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      ((fun x : Fin (k + m) → Fin w → ℝ => fun i j => x i (c j)) ⁻¹' E) =
      (Measure.pi (fun i : Fin (k + m) => Measure.pi (fun j : Fin k => (laws (tags i.val (c j))).law))).real E
      from hEq]
  exact hSmall.original_scaled_row_minor_exponential hδ hp hp1 hk
    (fun n j => tags n (c j)) (fun n j => θ n (c j)) (fun n j => hθ n (c j))
      (fun n j => D n (c j)) m (by exact_mod_cast hw)

end PeriodicBands
