module

public import NHBandPoisson.PoissonLineSwitchLocality
public import NHBandPoisson.IndependentPoissonRestrictionCoupling
public import NHBandPoisson.ProductProbabilityVariation

/-! Local switch measures on well-separated intervals can be coupled
to independent Poisson disk readouts with a Gaussian error bound. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson (stateLaw windowLaw boundedWindow_volume_lt_top)

set_option maxHeartbeats 14000000 in
theorem exists_poissonLocalLineSwitchMeasure_independentDiskCoupling {I : Type*} [Fintype I]
    (a r ρ : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hρ : ∀ i, 0 ≤ ρ i)
    (hDis : Pairwise (Disjoint on (fun i ↦ ball (a i : ℂ) (ρ i+2*r i)))) :
    let D i := ball (a i : ℂ) (ρ i+2*r i)
    let ν := Measure.pi (fun i ↦ stateLaw ((volume : Measure ℂ).restrict (D i)))
    ∃ P : Measure (State × (I → FinitePlanarPoisson.State)),
      P.map Prod.fst = law ∧ P.map Prod.snd = ν ∧
      ∀ᵐ p ∂P, ∀ i, 0 < borelWindowCount (ball (a i : ℂ) (ρ i)) p.1 →
        poissonLocalLineSwitchMeasure (a i) (r i) p.1 = finiteLocalLineSwitchMeasure (a i) (r i) (p.2 i) := by
  intro D ν
  have hArea (i j : I) (hij : i ≠ j) : volume (D i ∩ D j) = 0 := by
    rw [(hDis hij).inter_eq,measure_empty]
  obtain ⟨P,hS,hT,hCfg⟩ := exists_independentPoissonRestrictionCoupling D
    (fun _ ↦ measurableSet_ball) (fun _ ↦ isBounded_ball) hArea
  let π : MeasurePreserving Prod.fst P law := ⟨measurable_fst,hS⟩
  refine ⟨P,hS,hT,?_⟩
  filter_upwards [hCfg,π.quasiMeasurePreserving.ae (ae_distinct_radialSpectralPoint_distances 0),
    π.quasiMeasurePreserving.ae ae_atoms_eq_sum_radialSpectralPoint,
    π.quasiMeasurePreserving.ae ae_poissonLineSwitchObservation_measure_eq_count] with p hC h0 hA hO
  intro i hHit
  exact localLineSwitchMeasure_eq_of_restricted_disk p.1 (p.2 i) (a i) (r i) (ρ i) (hr i) h0 hA hO (hC i)
    (exists_radialSpectralPoint_mem_ball_of_count_pos p.1 (a i : ℂ) (ρ i) hA hHit)

end NHBandPoisson.PlanarPoissonSample
