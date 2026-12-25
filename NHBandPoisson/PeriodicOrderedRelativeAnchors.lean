module

public import NHBandPoisson.PoissonRelativeRadialAnchorArray
public import NHBandPoisson.PeriodicOrderedSampledAnchorProfileLaw
public import NHBandPoisson.ObservationLawFromCoupling

/-! All sampled anchors can be read on one circle relative to a
single reference eigenline on the same finite matrix. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Function
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

abbrev OrderedRelativeAnchorProfiles :=
  ℝ × (ℕ → Bool → (ℂ × UnitAddCircle) × CircleBlockProfileMark)

instance : BorelSpace OrderedRelativeAnchorProfiles := by
  have : SecondCountableTopology ((ℂ × UnitAddCircle) × CircleBlockProfileMark) := inferInstance
  have : BorelSpace (Bool → (ℂ × UnitAddCircle) × CircleBlockProfileMark) := inferInstance
  have : SecondCountableTopology (ℕ → Bool → (ℂ × UnitAddCircle) × CircleBlockProfileMark) := inferInstance
  infer_instance

def relativeOrderedAnchorProfiles (r : ℕ) (ref : Bool) (x : OrderedSampledAnchorProfiles) :
    OrderedRelativeAnchorProfiles :=
  let t := (x r ref).1.2
  (t, fun j b ↦ (((x j b).1.1, (↑((x j b).1.2 - t) : UnitAddCircle)), (x j b).2))

theorem continuous_relativeOrderedAnchorProfiles (r : ℕ) (ref : Bool) :
    Continuous (relativeOrderedAnchorProfiles r ref) := by
  have hRead (j : ℕ) (b : Bool) : Continuous (fun x : OrderedSampledAnchorProfiles ↦ x j b) :=
    (continuous_apply b).comp (continuous_apply j)
  have hRef : Continuous (fun x : OrderedSampledAnchorProfiles ↦ (x r ref).1.2) :=
    (continuous_snd.comp continuous_fst).comp (hRead r ref)
  apply hRef.prodMk
  apply continuous_pi
  intro j
  apply continuous_pi
  intro b
  have hSpectral := (continuous_fst.comp continuous_fst).comp (hRead j b)
  have hOffset := (AddCircle.continuous_mk' 1).comp
    (((continuous_snd.comp continuous_fst).comp (hRead j b)).sub hRef)
  exact (hSpectral.prodMk hOffset).prodMk (continuous_snd.comp (hRead j b))

theorem relativeOrderedAnchorProfiles_poisson_eq (r : ℕ) (ref : Bool) (x : MarkedPoissonSample.State) :
    relativeOrderedAnchorProfiles r ref (poissonOrderedSampledAnchorProfiles x) =
      ((MarkedPoissonSample.nearestMarkedPoint x r).2, fun j _ ↦
        (((MarkedPoissonSample.nearestMarkedPoint x j).1,
          (↑((MarkedPoissonSample.nearestMarkedPoint x j).2 - (MarkedPoissonSample.nearestMarkedPoint x r).2) :
            UnitAddCircle)), circleZeroProfileMark)) := rfl

def BulkPeriodicOrderedRelativeAnchorCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      ∃ P : Measure (FullAnchorCouplingSpace W L),
        P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law ∧
          (∀ n, P.map (fun p ↦ p.2 n) = fullOrientedLineAnchorLaw (W n) (L n)) ∧
          ∀ᵐ p ∂P, ∀ r ref,
            Tendsto (fun n ↦ relativeOrderedAnchorProfiles r ref (orderedFullSampledAnchorProfiles (s n) (z n) (p.2 n)))
              atTop (𝓝 (relativeOrderedAnchorProfiles r ref (poissonOrderedSampledAnchorProfiles p.1.1)))

theorem bulkPeriodicOrderedRelativeAnchorCoupling_of_ordered
    (hCoupling : BulkPeriodicOrderedSampledAnchorProfileCoupling) : BulkPeriodicOrderedRelativeAnchorCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  obtain ⟨P, hPoisson, hFull, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  refine ⟨P, hPoisson, hFull, ?_⟩
  filter_upwards [hAS] with p hp
  exact fun r ref ↦ (continuous_relativeOrderedAnchorProfiles r ref).continuousAt.tendsto.comp hp

def BulkPeriodicOrderedRelativeAnchorLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ r ref,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
        ((continuous_relativeOrderedAnchorProfiles r ref).measurable.comp
          (measurable_orderedFullSampledAnchorProfiles (s n) (z n)))) atTop
        (𝓝 (observationLaw MarkedPoissonSample.law
          ((continuous_relativeOrderedAnchorProfiles r ref).measurable.comp measurable_poissonOrderedSampledAnchorProfiles)))

theorem bulkPeriodicOrderedRelativeAnchorLaw_of_coupling
    (hCoupling : BulkPeriodicOrderedRelativeAnchorCoupling) : BulkPeriodicOrderedRelativeAnchorLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz r ref
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  obtain ⟨P, hPoisson, hFull, hT⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  let π n (p : FullAnchorCouplingSpace W L) := p.2 n
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  have hτ : MeasurePreserving τ P ν := ⟨measurable_fst.comp measurable_fst, hPoisson⟩
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp (hPoisson.symm ▸ inferInstance)
  have hR := (continuous_relativeOrderedAnchorProfiles r ref).measurable
  exact tendsto_observationLaw_of_measurePreserving_coupling P μ ν hπ hτ
    (fun n ↦ hR.comp (measurable_orderedFullSampledAnchorProfiles (s n) (z n)))
    (hR.comp measurable_poissonOrderedSampledAnchorProfiles) (hT.mono fun _ h ↦ h r ref)

abbrev PoissonRelativeAnchorInputs (r : ℕ) :=
  PlanarPoissonSample.State × (ℝ × (OtherNaturalRanks r → UnitAddCircle))

def poissonRelativeAnchorProduct (r : ℕ) : Measure (PoissonRelativeAnchorInputs r) :=
  PlanarPoissonSample.law.prod (uniformBlockLocationLaw.prod
    (Measure.infinitePi (fun _ : OtherNaturalRanks r ↦ (volume : Measure UnitAddCircle))))

def relativeAnchorProfilesFromPoissonProduct (r : ℕ) (x : PoissonRelativeAnchorInputs r) :
    OrderedRelativeAnchorProfiles :=
  (x.2.1, fun j _ ↦
    ((PlanarPoissonSample.radialSpectralPoint x.1 j,
      if h : j ≠ r then x.2.2 ⟨j, h⟩ else 0), circleZeroProfileMark))

theorem measurable_relativeAnchorProfilesFromPoissonProduct (r : ℕ) :
    Measurable (relativeAnchorProfilesFromPoissonProduct r) := by
  apply (measurable_fst.comp measurable_snd).prodMk
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro b
  apply (Measurable.prodMk _ _).prodMk measurable_const
  · exact (PlanarPoissonSample.measurable_radialSpectralPoint j).comp measurable_fst
  · change Measurable (fun x : PoissonRelativeAnchorInputs r ↦ if h : j ≠ r then x.2.2 ⟨j, h⟩ else 0)
    by_cases h : j ≠ r
    · rw [show (fun x : PoissonRelativeAnchorInputs r ↦ if h : j ≠ r then x.2.2 ⟨j, h⟩ else 0) =
          fun x ↦ x.2.2 ⟨j, h⟩ from funext (fun _ ↦ dif_pos h)]
      exact (measurable_pi_apply (⟨j, h⟩ : OtherNaturalRanks r)).comp
        (measurable_snd.comp measurable_snd)
    · rw [show (fun x : PoissonRelativeAnchorInputs r ↦ if h : j ≠ r then x.2.2 ⟨j, h⟩ else 0) =
          fun _ ↦ 0 from funext (fun _ ↦ dif_neg h)]
      exact measurable_const

theorem map_poissonOrderedRelativeAnchors_eq_product (r : ℕ) (ref : Bool) :
    MarkedPoissonSample.law.map (relativeOrderedAnchorProfiles r ref ∘ poissonOrderedSampledAnchorProfiles) =
      (poissonRelativeAnchorProduct r).map (relativeAnchorProfilesFromPoissonProduct r) := by
  let F (x : MarkedPoissonSample.State) := (MarkedPoissonSample.forgetLocations x,
    naturalReferenceAndOffsets r (MarkedPoissonSample.nearestLocationMarks x))
  have h₁ := MarkedPoissonSample.measurable_forgetLocations
  have hLoc : Measurable MarkedPoissonSample.nearestLocationMarks :=
    (MarkedPoissonSample.measurable_readSelectedLocations PlanarPoissonSample.measurable_radialLabel).comp
      (h₁.prodMk MarkedPoissonSample.measurable_locationArray)
  have hF : Measurable F := h₁.prodMk ((continuous_naturalReferenceAndOffsets r).measurable.comp hLoc)
  have hMap : MarkedPoissonSample.law.map F = poissonRelativeAnchorProduct r :=
    MarkedPoissonSample.map_law_poissonRelativeReferenceAndOffsets r
  rw [← hMap, Measure.map_map (measurable_relativeAnchorProfilesFromPoissonProduct r) hF]
  congr 1
  funext x
  change relativeOrderedAnchorProfiles r ref (poissonOrderedSampledAnchorProfiles x) =
    relativeAnchorProfilesFromPoissonProduct r (F x)
  rw [relativeOrderedAnchorProfiles_poisson_eq]
  apply Prod.ext
  · rfl
  · funext j b
    by_cases h : j = r
    · subst j
      simp [relativeAnchorProfilesFromPoissonProduct, F, MarkedPoissonSample.nearestMarkedPoint]
    · simp only [relativeAnchorProfilesFromPoissonProduct, F, naturalReferenceAndOffsets,
        MarkedPoissonSample.nearestMarkedPoint]
      first | rw [dif_pos h] | rw [if_pos h]

end NHBandPoisson
