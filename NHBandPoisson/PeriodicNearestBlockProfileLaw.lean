module

public import NHBandPoisson.PeriodicNearestBlockProfiles
public import NHBandPoisson.PhysicalBlockProfileAlmostSure

/-! The complete eigenline profiles in radial order converge jointly
with the vague profile and location observations. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

abbrev NearestBlockProfileObservation := OrderedBlockProfiles × BlockProfileJointObservation

instance : BorelSpace NearestBlockProfileObservation := by
  have : SecondCountableTopology OrderedBlockProfiles := inferInstance
  have : SecondCountableTopology BlockProfileJointObservation := inferInstance
  infer_instance

def periodicNearestBlockProfileObservation {W L : ℕ} (s : ℝ) (z : ℂ) (A : BandMatrix W L) :
    NearestBlockProfileObservation :=
  (periodicOrderedBlockProfiles s z A, periodicBlockProfileJointObservation s z A)

theorem measurable_periodicNearestBlockProfileObservation {W L : ℕ} (s : ℝ) (z : ℂ) :
    Measurable (periodicNearestBlockProfileObservation (W := W) (L := L) s z) :=
  (measurable_periodicOrderedBlockProfiles s z).prodMk (measurable_periodicBlockProfileJointObservation s z)

def poissonNearestBlockProfileObservation (x : MarkedPoissonSample.State) : NearestBlockProfileObservation :=
  (poissonOrderedBlockProfiles x, markedPoissonBlockProfileJointObservation x)

theorem measurable_poissonNearestBlockProfileObservation : Measurable poissonNearestBlockProfileObservation :=
  measurable_poissonOrderedBlockProfiles.prodMk measurable_markedPoissonBlockProfileJointObservation

def BulkPeriodicNearestBlockProfileLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
        (measurable_periodicNearestBlockProfileObservation (s n) (z n))) atTop
        (𝓝 (observationLaw MarkedPoissonSample.law measurable_poissonNearestBlockProfileObservation))

theorem bulkPeriodicNearestBlockProfileLaw_of_matching (hCoupling : BulkPhysicalBlockProfileCoupling) :
    BulkPeriodicNearestBlockProfileLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz s
  obtain ⟨P, hPoisson, hMatrix, hAlmost, hSub⟩ :=
    hCoupling δ hδ hδ' W L hW hL hN hScale z hz (fun k ↦ ball (0 : ℂ) k)
      (fun _ ↦ measurableSet_ball) (fun _ ↦ isBounded_ball) id (fun _ ↦ Set.Subset.rfl)
  let τ (p : WholeLocationCouplingSpace W L) := p.1.1
  let π n (p : WholeLocationCouplingSpace W L) := p.2 n
  let σ (p : WholeLocationCouplingSpace W L) := MarkedPoissonSample.forgetLocations (τ p)
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hσ : Measurable σ := MarkedPoissonSample.measurable_forgetLocations.comp hτ
  have hMap : P.map σ = PlanarPoissonSample.law := by
    change P.map (MarkedPoissonSample.forgetLocations ∘ τ) = _
    rw [← Measure.map_map MarkedPoissonSample.measurable_forgetLocations hτ, hPoisson,
      MarkedPoissonSample.map_law_forgetLocations]
  have hRank := ae_of_ae_map hσ.aemeasurable (hMap.symm ▸ PlanarPoissonSample.ae_radialLabel_ranked)
  have hOrder := ae_of_ae_map hσ.aemeasurable
    (hMap.symm ▸ PlanarPoissonSample.ae_radialLabel_strictMono_and_range)
  have hAtoms := ae_of_ae_map hσ.aemeasurable
    (hMap.symm ▸ PlanarPoissonSample.ae_atoms_eq_sum_radialSpectralPoint)
  have hNorm := ae_of_ae_map hτ.aemeasurable (hPoisson.symm ▸ MarkedPoissonSample.ae_distinct_label_norms)
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hPoisson.symm ▸ inferInstance)
  let F n := periodicNearestBlockProfileObservation (W := W n) (L := L n) (s n) (z n)
  let G := poissonNearestBlockProfileObservation
  have hF n : Measurable (F n) := measurable_periodicNearestBlockProfileObservation (s n) (z n)
  have hG : Measurable G := measurable_poissonNearestBlockProfileObservation
  have hY n : observationLaw P ((hF n).comp (hπ n)) =
      observationLaw (matrixLaw (W n) (L n)) (hF n) := by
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
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨φ, hφ, hMatch⟩ := hSub ψ hψ
  refine ⟨φ, tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hF (ψ (φ n))).comp (hπ (ψ (φ n))))
    (hG.comp hτ) ?_⟩
  filter_upwards [hMatch, hAlmost, hRank, hOrder, hAtoms, hNorm] with p hp hAS hR hO hA hQ
  let A n := p.2 (ψ (φ n))
  let S n := s (ψ (φ n))
  let Z n := z (ψ (φ n))
  let x := τ p
  have hNear := tendsto_periodicOrderedBlockProfiles_of_matching A S Z x hR hO.1 hA hQ hp
  have hVague := tendsto_periodicBlockProfileObservation_of_matching A S Z x hp
  exact hNear.prodMk_nhds (hVague.prodMk_nhds (hAS.comp (hψ.comp hφ.tendsto_atTop)))

def BulkPeriodicNearestBlockProfileCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      ∃ P : Measure (WholeLocationCouplingSpace W L),
        P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law ∧
          (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
          ∀ᵐ p ∂P, Tendsto (fun n ↦ periodicNearestBlockProfileObservation (s n) (z n) (p.2 n))
            atTop (𝓝 (poissonNearestBlockProfileObservation p.1.1))

theorem bulkPeriodicNearestBlockProfileCoupling_of_law (hLaw : BulkPeriodicNearestBlockProfileLaw) :
    BulkPeriodicNearestBlockProfileCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz s
  exact exists_fullSequenceObservationCoupling_of_pseudometrizable
    (fun n ↦ matrixLaw (W n) (L n)) MarkedPoissonSample.law
    (fun n ↦ periodicNearestBlockProfileObservation (s n) (z n))
    (fun n ↦ measurable_periodicNearestBlockProfileObservation (s n) (z n))
    poissonNearestBlockProfileObservation measurable_poissonNearestBlockProfileObservation
    (hLaw δ hδ hδ' W L hW hL hN hScale z hz)

end NHBandPoisson
