module

public import NHBandPoisson.PeriodicSampledAnchorVagueConvergence

/-! The ordered anchors and centered profiles converge jointly
with the corresponding whole-plane marked point measure. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function Topology
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

abbrev SampledAnchorProfileJointObservation :=
  OrderedSampledAnchorProfiles × SampledAnchorProfileObservation

instance : BorelSpace SampledAnchorProfileJointObservation := by
  have : SecondCountableTopology OrderedSampledAnchorProfiles := inferInstance
  have : SecondCountableTopology SampledAnchorProfileObservation := inferInstance
  infer_instance

def periodicSampledAnchorProfileJointObservation {W L : ℕ} [NeZero L]
    [NeZero (Fintype.card (Site W L))] (s : ℝ) (z : ℂ) (p : FullAnchorInput W L) :
    SampledAnchorProfileJointObservation :=
  (orderedFullSampledAnchorProfiles s z p, periodicSampledAnchorProfileObservation s z p)

theorem measurable_periodicSampledAnchorProfileJointObservation {W L : ℕ} [NeZero L]
    [NeZero (Fintype.card (Site W L))] (s : ℝ) (z : ℂ) :
    Measurable (periodicSampledAnchorProfileJointObservation (W := W) (L := L) s z) :=
  (measurable_orderedFullSampledAnchorProfiles s z).prodMk (measurable_periodicSampledAnchorProfileObservation s z)

def poissonSampledAnchorProfileJointObservation (x : MarkedPoissonSample.State) :
    SampledAnchorProfileJointObservation :=
  (poissonOrderedSampledAnchorProfiles x, MarkedPoissonSample.sampledAnchorProfileConfiguration x)

theorem measurable_poissonSampledAnchorProfileJointObservation :
    Measurable poissonSampledAnchorProfileJointObservation :=
  measurable_poissonOrderedSampledAnchorProfiles.prodMk
    MarkedPoissonSample.continuous_sampledAnchorProfileConfiguration.measurable

def BulkPeriodicSampledAnchorProfileJointCoupling : Prop :=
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
          ∀ᵐ p ∂P, Tendsto (fun n ↦ periodicSampledAnchorProfileJointObservation (s n) (z n) (p.2 n)) atTop
            (𝓝 (poissonSampledAnchorProfileJointObservation p.1.1))

theorem bulkPeriodicSampledAnchorProfileJointCoupling_of_ordered
    (hCoupling : BulkPeriodicOrderedSampledAnchorProfileCoupling) :
    BulkPeriodicSampledAnchorProfileJointCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  obtain ⟨P, hPoisson, hMatrix, hT⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  refine ⟨P, hPoisson, hMatrix, ?_⟩
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  let σ (p : FullAnchorCouplingSpace W L) := MarkedPoissonSample.forgetLocations (τ p)
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hσ : Measurable σ := MarkedPoissonSample.measurable_forgetLocations.comp hτ
  have hMap : P.map σ = PlanarPoissonSample.law := by
    change P.map (MarkedPoissonSample.forgetLocations ∘ τ) = _
    rw [← Measure.map_map MarkedPoissonSample.measurable_forgetLocations hτ, hPoisson,
      MarkedPoissonSample.map_law_forgetLocations]
  have hOrder := ae_of_ae_map hσ.aemeasurable
    (hMap.symm ▸ PlanarPoissonSample.ae_radialLabel_strictMono_and_range)
  have hAtoms := ae_of_ae_map hσ.aemeasurable
    (hMap.symm ▸ PlanarPoissonSample.ae_atoms_eq_sum_radialSpectralPoint)
  have hMarked := ae_of_ae_map hτ.aemeasurable
    (hPoisson.symm ▸ MarkedPoissonSample.ae_sampledAnchorProfileAtoms_eq_sum_radial)
  filter_upwards [hT, hOrder, hAtoms, hMarked] with p hp ho ha hm
  exact hp.prodMk_nhds (tendsto_periodicSampledAnchorProfileObservation_of_ordered hN s z p.2 (τ p)
    ho.1 ha hm hp)

def BulkPeriodicSampledAnchorProfileJointLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
        (measurable_periodicSampledAnchorProfileJointObservation (s n) (z n))) atTop
        (𝓝 (observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation))

theorem bulkPeriodicSampledAnchorProfileJointLaw_of_coupling
    (hCoupling : BulkPeriodicSampledAnchorProfileJointCoupling) : BulkPeriodicSampledAnchorProfileJointLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  obtain ⟨P, hPoisson, hMatrix, hT⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  let π n (p : FullAnchorCouplingSpace W L) := p.2 n
  let F n := periodicSampledAnchorProfileJointObservation (W := W n) (L := L n) (s n) (z n)
  let G := poissonSampledAnchorProfileJointObservation
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hF n : Measurable (F n) := measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)
  have hG : Measurable G := measurable_poissonSampledAnchorProfileJointObservation
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hPoisson.symm ▸ inferInstance)
  have hY n : observationLaw P ((hF n).comp (hπ n)) =
      observationLaw (fullOrientedLineAnchorLaw (W n) (L n)) (hF n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (F n ∘ π n) = _
    rw [← Measure.map_map (hF n) (hπ n), hMatrix n]
    rfl
  have hZ : observationLaw P (hG.comp hτ) = observationLaw MarkedPoissonSample.law hG := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (G ∘ τ) = _
    rw [← Measure.map_map hG hτ, hPoisson]
    rfl
  simp_rw [← hY, ← hZ]
  exact tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hF n).comp (hπ n)) (hG.comp hτ) hT

end NHBandPoisson
