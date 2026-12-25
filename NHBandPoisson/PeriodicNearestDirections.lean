module

public import NHBandPoisson.PeriodicNearestRadialGaps
public import NHBandPoisson.PoissonOrderedDirections

/-! Near-center radial spacings, angles, and block locations converge
to three independent sequences with their explicit product laws. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped Topology

namespace NHBandPoisson

theorem continuousAt_planarDirection_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    ContinuousAt planarDirection w := by
  let T := ({0}ᶜ : Set ℂ)
  have hT : IsOpen T := isClosed_singleton.isOpen_compl
  have hC : ContinuousOn planarDirection T := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : T.domRestrict planarDirection = fun z : T ↦ (homeomorphUnitSphereProd ℂ z).1 :=
      funext planarDirection_subtype_val
    rw [he]
    exact (homeomorphUnitSphereProd ℂ).continuous.fst
  have hW : w ∈ T := hw
  exact hC.continuousAt (hT.mem_nhds hW)

abbrev RadialAngularLocations := ((ℕ → ℝ) × (ℕ → PlanarDirection)) × (ℕ → ℝ)

instance : BorelSpace RadialAngularLocations := by
  have : SecondCountableTopology (ℕ → ℝ) := inferInstance
  have : SecondCountableTopology (ℕ → PlanarDirection) := inferInstance
  have : BorelSpace (ℕ → ℝ) := inferInstance
  have : BorelSpace (ℕ → PlanarDirection) := inferInstance
  infer_instance

def radialAngularLocations (maximizer b : Bool) (p : OrderedMarkedPoints) : RadialAngularLocations :=
  (( (radialGapsAndLocations maximizer b p).1, fun j ↦ planarDirection (p j maximizer b).1),
    (radialGapsAndLocations maximizer b p).2)

theorem measurable_radialAngularLocations (maximizer b : Bool) :
    Measurable (radialAngularLocations maximizer b) := by
  have h := (continuous_radialGapsAndLocations maximizer b).measurable
  have hD : Measurable (fun p : OrderedMarkedPoints ↦ fun j ↦ planarDirection (p j maximizer b).1) :=
    Measurable.of_eval fun j ↦ measurable_planarDirection.comp (measurable_fst.comp
      ((measurable_pi_apply b).comp ((measurable_pi_apply maximizer).comp (measurable_pi_apply j))))
  exact ((measurable_fst.comp h).prodMk hD).prodMk (measurable_snd.comp h)

theorem tendsto_radialAngularLocations {I : Type*} {l : Filter I} {p : I → OrderedMarkedPoints}
    {q : OrderedMarkedPoints} (h : Tendsto p l (𝓝 q)) (maximizer b : Bool)
    (hQ : ∀ j, (q j maximizer b).1 ≠ 0) :
    Tendsto (fun i ↦ radialAngularLocations maximizer b (p i)) l (𝓝 (radialAngularLocations maximizer b q)) := by
  have hL := ((continuous_radialGapsAndLocations maximizer b).tendsto q).comp h
  have hD : Tendsto (fun i j ↦ planarDirection (p i j maximizer b).1) l
      (𝓝 (fun j ↦ planarDirection (q j maximizer b).1)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hP := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h j) maximizer) b
    exact (continuousAt_planarDirection_of_ne_zero (hQ j)).tendsto.comp hP.fst_nhds
  exact (hL.fst_nhds.prodMk_nhds hD).prodMk_nhds hL.snd_nhds

def independentRadialAngularLocationsLaw : ProbabilityMeasure RadialAngularLocations := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact ⟨((Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ uniformPlanarDirectionLaw))).prod
      (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)), inferInstance⟩

def BulkPeriodicNearestRadialAngularLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ (maximizer b : Bool),
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
        ((measurable_radialAngularLocations maximizer b).comp
          (measurable_periodicOrderedMarkedPoints (s n) (z n)))) atTop (𝓝 independentRadialAngularLocationsLaw)

theorem bulkPeriodicNearestRadialAngularLaw_of_coupling
    (hCoupling : BulkPeriodicNearestMarkedCoupling) : BulkPeriodicNearestRadialAngularLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz m b s
  obtain ⟨P, hPoisson, hMatrix, hAlmost⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  let τ (p : WholeLocationCouplingSpace W L) := p.1.1
  let π n (p : WholeLocationCouplingSpace W L) := p.2 n
  let φ := MarkedPoissonSample.forgetLocations ∘ τ
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hPoisson.symm ▸ inferInstance)
  have hφ : Measurable φ := MarkedPoissonSample.measurable_forgetLocations.comp hτ
  have hMap : P.map φ = PlanarPoissonSample.law := by
    unfold φ
    rw [← Measure.map_map MarkedPoissonSample.measurable_forgetLocations hτ, hPoisson,
      MarkedPoissonSample.map_law_forgetLocations]
  have hNonzero := ae_of_ae_map hφ.aemeasurable (hMap.symm ▸ PlanarPoissonSample.ae_radialSpectralPoint_ne_zero)
  let Y n := radialAngularLocations m b ∘ periodicOrderedMarkedPoints (W := W n) (L := L n) (s n) (z n)
  let Z := radialAngularLocations m b ∘ poissonOrderedMarkedPoints
  have hY n : Measurable (Y n) :=
    (measurable_radialAngularLocations m b).comp (measurable_periodicOrderedMarkedPoints (s n) (z n))
  have hZ : Measurable Z := (measurable_radialAngularLocations m b).comp measurable_poissonOrderedMarkedPoints
  have hAS : ∀ᵐ p ∂P, Tendsto (fun n ↦ Y n (π n p)) atTop (𝓝 (Z (τ p))) := by
    filter_upwards [hAlmost, hNonzero] with p hp hn
    exact tendsto_radialAngularLocations hp m b hn
  have hT := tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hY n).comp (hπ n)) (hZ.comp hτ) hAS
  have hSource n : observationLaw P ((hY n).comp (hπ n)) =
      observationLaw (matrixLaw (W n) (L n)) (hY n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (Y n ∘ π n) = _
    rw [← Measure.map_map (hY n) (hπ n), hMatrix n]
    rfl
  have hTarget : observationLaw P (hZ.comp hτ) = independentRadialAngularLocationsLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (Z ∘ τ) = _
    rw [← Measure.map_map hZ hτ, hPoisson]
    exact MarkedPoissonSample.map_law_gaps_directions_locations
  simpa only [hSource, hTarget] using hT

end NHBandPoisson
