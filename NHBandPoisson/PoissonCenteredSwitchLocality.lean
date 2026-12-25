module

public import NHBandPoisson.CenteredSwitchMarksOnInterval
public import NHBandPoisson.PoissonCenteredLineSwitchProcess
public import NHBandPoisson.PoissonSwitchWindowEmbedding
public import NHBandPoisson.PoissonLineSwitchLocality
public import NHBandPoisson.IndependentPoissonRestrictionCoupling

/-! A local disk determines both atom displacements at every switch
on the observation interval when the inner disk contains an atom. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option synthInstance.maxSize 1024

def finiteLocalCenteredSwitchMeasure (a r : ℝ) (q : FinitePlanarPoisson.State) : Measure SegmentSwitchMark :=
  (centeredLineSwitchCountingMeasure (fun i : Fin q.1 ↦ q.2 i.val)).restrict (Prod.fst ⁻¹' Ioo a (a+r))

theorem measurable_finiteLocalCenteredSwitchMeasure (a r : ℝ) :
    Measurable (finiteLocalCenteredSwitchMeasure a r) := by
  apply measurable_from_prod_countable_right
  intro m
  exact (measurable_restrict_measure (measurable_fst measurableSet_Ioo)).comp
    (measurable_centeredLineSwitchCountingMeasure (fun i : Fin m ↦ measurable_pi_apply i.val))

namespace PlanarPoissonSample

def poissonLocalCenteredSwitchMeasure (a r : ℝ) (p : State) : Measure SegmentSwitchMark :=
  (poissonCenteredLineSwitchMeasure p).restrict (Prod.fst ⁻¹' Ioo a (a+r))

theorem measurable_poissonLocalCenteredSwitchMeasure (a r : ℝ) :
    Measurable (poissonLocalCenteredSwitchMeasure a r) :=
  (measurable_restrict_measure (measurable_fst measurableSet_Ioo)).comp
    measurable_poissonCenteredLineSwitchMeasure

set_option maxHeartbeats 14000000 in
theorem localCenteredSwitchMeasure_eq_of_restricted_disk (p : State) (q : FinitePlanarPoisson.State)
    (a r ρ : ℝ) (hr : 0 ≤ r)
    (hX : Injective (radialSpectralPoint p))
    (hA : atoms p = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint p j)))
    (hLocal : (FinitePlanarPoisson.configuration q).measure = (atoms p).restrict (ball (a:ℂ) (ρ+2*r)))
    (hHit : ∃ j, dist (radialSpectralPoint p j) (a:ℂ) < ρ) :
    poissonLocalCenteredSwitchMeasure a r p = finiteLocalCenteredSwitchMeasure a r q := by
  obtain ⟨f,j₀,hF,hFar⟩ := exists_switchWindowEmbedding_of_restrictedDisk p q a r ρ hr hX hA hLocal hHit
  have hMark := centeredLineSwitchMarks_inter_eq_of_far_outside (radialSpectralPoint p) f j₀ a r hFar
  rw [hF] at hMark
  have hB : MeasurableSet ((Prod.fst : SegmentSwitchMark → ℝ) ⁻¹' Ioo a (a+r)) :=
    measurable_fst measurableSet_Ioo
  rw [poissonLocalCenteredSwitchMeasure,poissonCenteredLineSwitchMeasure,finiteLocalCenteredSwitchMeasure,
    centeredLineSwitchCountingMeasure,centeredLineSwitchCountingMeasure,Measure.restrict_restrict hB,
    Measure.restrict_restrict hB,inter_comm _ (centeredLineSwitchMarks (radialSpectralPoint p)),hMark,inter_comm]

set_option maxHeartbeats 16000000 in
theorem exists_poissonLocalCenteredSwitchMeasure_independentDiskCoupling {I : Type*} [Fintype I]
    (a r ρ : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hDis : Pairwise (Disjoint on (fun i ↦ ball (a i : ℂ) (ρ i+2*r i)))) :
    let D i := ball (a i : ℂ) (ρ i+2*r i)
    let ν := Measure.pi (fun i ↦ FinitePlanarPoisson.stateLaw ((volume : Measure ℂ).restrict (D i)))
    ∃ P : Measure (State × (I → FinitePlanarPoisson.State)),
      P.map Prod.fst = law ∧ P.map Prod.snd = ν ∧
      ∀ᵐ p ∂P, ∀ i, 0 < borelWindowCount (ball (a i : ℂ) (ρ i)) p.1 →
        poissonLocalCenteredSwitchMeasure (a i) (r i) p.1 =
          finiteLocalCenteredSwitchMeasure (a i) (r i) (p.2 i) := by
  intro D ν
  have hArea (i j : I) (hij : i ≠ j) : volume (D i ∩ D j) = 0 := by
    rw [(hDis hij).inter_eq,measure_empty]
  obtain ⟨P,hS,hT,hCfg⟩ := exists_independentPoissonRestrictionCoupling D
    (fun _ ↦ measurableSet_ball) (fun _ ↦ isBounded_ball) hArea
  let π : MeasurePreserving Prod.fst P law := ⟨measurable_fst,hS⟩
  refine ⟨P,hS,hT,?_⟩
  filter_upwards [hCfg,π.quasiMeasurePreserving.ae (ae_distinct_radialSpectralPoint_distances 0),
    π.quasiMeasurePreserving.ae ae_atoms_eq_sum_radialSpectralPoint] with p hC h0 hA
  have hX : Injective (radialSpectralPoint p.1) := fun _ _ he ↦ h0 (congrArg (fun z : ℂ ↦ dist z 0) he)
  intro i hi
  exact localCenteredSwitchMeasure_eq_of_restricted_disk p.1 (p.2 i) (a i) (r i) (ρ i) (hr i)
    hX hA (hC i) (exists_radialSpectralPoint_mem_ball_of_count_pos p.1 (a i : ℂ) (ρ i) hA hi)

end PlanarPoissonSample

end NHBandPoisson
