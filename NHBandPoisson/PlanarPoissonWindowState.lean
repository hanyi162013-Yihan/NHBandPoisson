module

public import NHBandPoisson.FiniteStateConcatenation
public import NHBandPoisson.UnitPoissonWindowRestriction

/-! A finite enumeration of the restriction of the full planar
Poisson sample to a bounded observation window. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped BigOperators ENNReal

namespace NHBandPoisson.PlanarPoissonSample

noncomputable section

open FinitePlanarPoisson (appendState restrictState)

def prefixState (x : State) : ℕ → FinitePlanarPoisson.State
  | 0 => (0, fun _ ↦ 0)
  | k+1 => appendState (prefixState x k) (PlanarPoissonWindow.toFiniteState (x k))

theorem measurable_prefixState (k : ℕ) : Measurable (fun x ↦ prefixState x k) := by
  induction k with
  | zero => exact measurable_const
  | succ k hk =>
    exact FinitePlanarPoisson.measurable_appendState.comp
      (hk.prodMk ((PlanarPoissonWindow.measurable_toFiniteState k).comp (measurable_pi_apply k)))

theorem measure_configuration_prefixState (x : State) (k : ℕ) :
    (FinitePlanarPoisson.configuration (prefixState x k)).measure =
      ∑ m ∈ Finset.range k, PlanarPoissonWindow.atoms (x m) := by
  induction k with
  | zero => simp [prefixState,FinitePlanarPoisson.measure_configuration]
  | succ k hk =>
    rw [prefixState,FinitePlanarPoisson.measure_configuration_appendState,hk,Finset.sum_range_succ,
      FinitePlanarPoisson.measure_configuration]
    rfl

/-- Enumerate the points of the full sample in a Borel window
inside the radius-`k` ball. -/
def boundedWindowState (k : ℕ) (B : Set ℂ) (x : State) : FinitePlanarPoisson.State :=
  restrictState B (prefixState x k)

theorem measurable_boundedWindowState (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (boundedWindowState k B) :=
  (FinitePlanarPoisson.measurable_restrictState hB).comp (measurable_prefixState k)

theorem configuration_boundedWindowState (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B)
    (hSub : B ⊆ ball (0:ℂ) k) (x : State) :
    FinitePlanarPoisson.configuration (boundedWindowState k B x) = restrictedConfiguration B x := by
  apply PlanarVagueMeasure.ext_measure
  apply Measure.ext
  intro S hS
  change (FinitePlanarPoisson.configuration (restrictState B (prefixState x k))).measure S =
    (atoms x).restrict B S
  rw [FinitePlanarPoisson.measure_configuration_restrictState hB,Measure.restrict_apply hS,
    Measure.restrict_apply hS,measure_configuration_prefixState,Measure.finsetSum_apply,
    atoms_apply_eq_finsetSum_of_subset_ball x k (hS.inter hB) (inter_subset_right.trans hSub)]

theorem map_law_configuration_boundedWindowState (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B)
    (hSub : B ⊆ ball (0:ℂ) k) (hBb : Bornology.IsBounded B) :
    law.map (FinitePlanarPoisson.configuration ∘ boundedWindowState k B) =
      (FinitePlanarPoisson.windowLaw B hBb:Measure PlanarVagueMeasure) := by
  rw [show FinitePlanarPoisson.configuration ∘ boundedWindowState k B = restrictedConfiguration B
    from funext (configuration_boundedWindowState k hB hSub)]
  exact map_law_restrictedConfiguration hB hBb

end

end NHBandPoisson.PlanarPoissonSample
