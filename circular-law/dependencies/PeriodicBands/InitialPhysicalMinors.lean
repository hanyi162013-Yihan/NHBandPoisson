module

public import PeriodicBands.AllSparseSupportExponential
public import PeriodicBands.InitialMinorPersistence

/-! # Initial support events on the actual full independent array -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def InitialPhysicalMinorFailure {w : ℕ} (δ : ℝ) (θ : ℕ → Fin w → ℝ)
    (D : ℕ → Fin w → ℂ) (n : ℕ) : Set (Fin n → Fin w → ℝ) :=
  {x | ∃ s : ColumnSupport w (sparseMinorDimension w),
    ¬HasLargeRowMinor (δ / ((sparseMinorDimension w : ℝ) * Real.sqrt w))
      (fun i : Fin n => fun j => physicalOriginalRow (w : ℝ) (θ i.val) (D i.val) (x i) (s.embedding j))}

theorem initialPhysicalMinorFailure_measurableSet {w : ℕ} (δ : ℝ) (θ : ℕ → Fin w → ℝ)
    (D : ℕ → Fin w → ℂ) (n : ℕ) : MeasurableSet (InitialPhysicalMinorFailure δ θ D n) := by
  classical
  simp only [InitialPhysicalMinorFailure, Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro s
  have hA : Measurable (fun x : Fin n → Fin w → ℝ => fun i : Fin n => fun j =>
      physicalOriginalRow (w : ℝ) (θ i.val) (D i.val) (x i) (s.embedding j)) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (PiLp.continuous_apply 2 _ (s.embedding j)).measurable.comp
      ((physicalOriginalRow_continuous _ _ _).measurable.comp (measurable_pi_apply i))
  exact ((hasLargeRowMinor_measurableSet _).preimage hA).compl

theorem FixedEntryConcentration.initial_physical_minors_exponential
    {F : Type*} {laws : F → RealEntryLaw} {ell δ p : ℝ}
    (hSmall : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ w : ℕ in atTop, ∀ tags : ℕ → Fin w → F, ∀ θ : ℕ → Fin w → ℝ,
      (∀ n j, ell ≤ θ n j) → ∀ D : ℕ → Fin w → ℂ, ∀ m : ℕ, (w : ℝ) / 2 ≤ m →
      ∀ N : ℕ, ∀ hN : sparseMinorDimension w + m ≤ N,
      (Measure.pi (fun i : Fin N => Measure.pi (fun j => (laws (tags i.val j)).law))).real
        (finiteHistoryPrefix hN ⁻¹' InitialPhysicalMinorFailure δ θ D (sparseMinorDimension w + m)) ≤
          Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
            Real.exp (-(Real.log (greedyExponentialParameter p) / 4) * w) := by
  filter_upwards [hSmall.original_all_sparse_support_minors_exponential hδ hp hp1,
    eventually_ge_atTop (1 : ℕ)] with w hAll hw
  intro tags θ hθ D m hm N hN
  have hE := initialPhysicalMinorFailure_measurableSet δ θ D (sparseMinorDimension w + m)
  have hMP := finiteHistoryPrefix_measurePreserving
    (fun i => Measure.pi (fun j => (laws (tags i j)).law)) hN
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  rw [show (Measure.pi (fun i : Fin N => Measure.pi (fun j => (laws (tags i.val j)).law))).real
    (finiteHistoryPrefix hN ⁻¹' InitialPhysicalMinorFailure δ θ D (sparseMinorDimension w + m)) =
      (Measure.pi (fun i : Fin (sparseMinorDimension w + m) => Measure.pi (fun j => (laws (tags i.val j)).law))).real
        (InitialPhysicalMinorFailure δ θ D (sparseMinorDimension w + m)) from hEq]
  simpa only [InitialPhysicalMinorFailure, physicalOriginalRow_apply (by exact_mod_cast hw : (0 : ℝ) < w)]
    using hAll tags θ hθ D m hm

end PeriodicBands
