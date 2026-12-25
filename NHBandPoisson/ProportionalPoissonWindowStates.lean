module

public import NHBandPoisson.ProportionalPoissonSampleConfiguration
public import NHBandPoisson.FinitePoissonWindowImages
public import NHBandPoisson.FiniteStateFamilyConcatenation
public import NHBandPoisson.PlanarPoissonWindowState

/-! Enumerate finite windows of the proportional Poisson samples and
of their two parent superpositions. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Function
open scoped ENNReal BigOperators Topology

namespace NHBandPoisson

open PlanarVagueMeasure
open FinitePlanarPoisson (mapLocations appendFamilyStates)

def dilatedPoissonWindowState (r : Ioi (0:ℝ)) (k : ℕ) (x : PlanarPoissonSample.State) :
    FinitePlanarPoisson.State :=
  let U := (fun w : ℂ ↦ (r:ℝ) • w) ⁻¹' ball (0:ℂ) (k:ℝ)
  mapLocations (fun w : ℂ ↦ (r:ℝ) • w) (PlanarPoissonSample.boundedWindowState ⌈(k:ℝ)/(r:ℝ)⌉₊ U x)

theorem measurable_dilatedPoissonWindowState (r : Ioi (0:ℝ)) (k : ℕ) :
    Measurable (dilatedPoissonWindowState r k) :=
  (FinitePlanarPoisson.measurable_mapLocations (measurable_const_smul _)).comp
    (PlanarPoissonSample.measurable_boundedWindowState _ (measurable_const_smul _ measurableSet_ball))

theorem measure_configuration_dilatedPoissonWindowState (r : Ioi (0:ℝ)) (k : ℕ)
    (x : PlanarPoissonSample.State) :
    (FinitePlanarPoisson.configuration (dilatedPoissonWindowState r k x)).measure=
      (dilate r (PlanarPoissonSample.configuration x)).measure.restrict (ball 0 (k:ℝ)) := by
  let F (w : ℂ) := (r:ℝ) • w
  let U := F ⁻¹' ball (0:ℂ) (k:ℝ)
  have hF : Measurable F := measurable_const_smul _
  have hU : MeasurableSet U := hF measurableSet_ball
  have hSub : U⊆ball (0:ℂ) (⌈(k:ℝ)/(r:ℝ)⌉₊:ℝ) := by
    intro w hw
    change F w ∈ ball (0:ℂ) (k:ℝ) at hw
    have hw' : ‖F w‖<(k:ℝ) := by simpa only [mem_ball,dist_zero_right] using hw
    rw [show ‖F w‖=(r:ℝ)*‖w‖ from by unfold F; rw [norm_smul,Real.norm_of_nonneg r.property.le]] at hw'
    rw [mem_ball,dist_zero_right]
    exact ((lt_div_iff₀ r.property).mpr (by simpa only [mul_comm] using hw')).trans_le (Nat.le_ceil _)
  change (FinitePlanarPoisson.configuration (mapLocations F
      (PlanarPoissonSample.boundedWindowState ⌈(k:ℝ)/(r:ℝ)⌉₊ U x))).measure =
    ((PlanarPoissonSample.atoms x).map F).restrict (ball 0 (k:ℝ))
  rw [FinitePlanarPoisson.measure_configuration_mapLocations hF,
    PlanarPoissonSample.configuration_boundedWindowState _ hU hSub,
    Measure.restrict_map hF measurableSet_ball]
  rfl

variable {I : Type*} [Fintype I]

def proportionalPartitionPoissonWindowStates (p : I → Ioi (0:ℝ)) (k : ℕ)
    (x : I → PlanarPoissonSample.State) (c : Option (Option I)) : FinitePlanarPoisson.State :=
  let q (i : I) := dilatedPoissonWindowState (inverseSqrtScale (p i)) k (x i)
  c.elim (appendFamilyStates q) (fun j ↦ j.elim (appendFamilyStates q) q)

theorem measurable_proportionalPartitionPoissonWindowStates (p : I → Ioi (0:ℝ)) (k : ℕ)
    (c : Option (Option I)) :
    Measurable (fun x ↦ proportionalPartitionPoissonWindowStates p k x c) := by
  let q (x : I → PlanarPoissonSample.State) (i : I) := dilatedPoissonWindowState (inverseSqrtScale (p i)) k (x i)
  have hq (i : I) : Measurable (fun x ↦ q x i) :=
    (measurable_dilatedPoissonWindowState _ _).comp (measurable_pi_apply i)
  have hSum := FinitePlanarPoisson.measurable_appendFamilyStates.comp (Measurable.of_eval hq)
  cases c with
  | none => exact hSum
  | some c =>
    cases c with
    | none => exact hSum
    | some i => exact hq i

theorem measure_configuration_proportionalPartitionPoissonWindowStates (p : I → Ioi (0:ℝ))
    (k : ℕ) (x : I → PlanarPoissonSample.State) (c : Option (Option I)) :
    (FinitePlanarPoisson.configuration (proportionalPartitionPoissonWindowStates p k x c)).measure=
      (proportionalPartitionPoissonSample p x c).measure.restrict
        (ball 0 (k:ℝ)) := by
  let q (i : I) := dilatedPoissonWindowState (inverseSqrtScale (p i)) k (x i)
  let G := proportionalPoissonSampleConfiguration p x
  have hq (i : I) : (FinitePlanarPoisson.configuration (q i)).measure=(G i).measure.restrict (ball 0 (k:ℝ)) :=
    measure_configuration_dilatedPoissonWindowState _ _ _
  have hSum : (FinitePlanarPoisson.configuration (appendFamilyStates q)).measure=
      (superpose G).measure.restrict (ball 0 (k:ℝ)) := by
    rw [FinitePlanarPoisson.measure_configuration_appendFamilyStates]
    simp_rw [hq]
    apply Measure.ext
    intro B hB
    change (∑ i,(G i).measure.restrict (ball 0 (k:ℝ))) B=
      (∑ i,(G i).measure).restrict (ball 0 (k:ℝ)) B
    rw [Measure.finsetSum_apply,Measure.restrict_apply hB,Measure.finsetSum_apply]
    simp_rw [Measure.restrict_apply hB]
  cases c with
  | none => exact hSum
  | some c =>
    cases c with
    | none => exact hSum
    | some i => exact hq i

end NHBandPoisson
