module

public import NHBandPoisson.PeriodicNearestMarkedPoints
public import NHBandPoisson.WeakObservationLawStability

/-! The array of radially ordered near-center eigenvalue observations
converges almost surely on a coupling with exact marginals. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set Function
open scoped Topology

namespace NHBandPoisson

abbrev OrderedMarkedPoints := ℕ → Bool → Bool → ℂ × ℝ

instance : BorelSpace OrderedMarkedPoints := by
  have : SecondCountableTopology (Bool → ℂ × ℝ) := inferInstance
  have : BorelSpace (Bool → ℂ × ℝ) := inferInstance
  have : SecondCountableTopology (Bool → Bool → ℂ × ℝ) := inferInstance
  have : BorelSpace (Bool → Bool → ℂ × ℝ) := inferInstance
  infer_instance

def periodicOrderedMarkedPoints {W L : ℕ} (s : ℝ) (z : ℂ) (A : BandMatrix W L) : OrderedMarkedPoints :=
  fun r maximizer b ↦ periodicNearestMarkedPoint maximizer b s z A r

theorem measurable_periodicOrderedMarkedPoints {W L : ℕ} (s : ℝ) (z : ℂ) :
    Measurable (periodicOrderedMarkedPoints (W := W) (L := L) s z) :=
  Measurable.of_eval fun r ↦ Measurable.of_eval fun m ↦ Measurable.of_eval fun b ↦
    measurable_periodicNearestMarkedPoint m b s z r

def poissonOrderedMarkedPoints (x : MarkedPoissonSample.State) : OrderedMarkedPoints :=
  fun r _ _ ↦ MarkedPoissonSample.nearestMarkedPoint x r

theorem measurable_poissonOrderedMarkedPoints : Measurable poissonOrderedMarkedPoints :=
  Measurable.of_eval fun r ↦ Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
    MarkedPoissonSample.measurable_nearestMarkedPoint r

def BulkPeriodicNearestMarkedCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      ∃ P : Measure (WholeLocationCouplingSpace W L),
        P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law ∧
          (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
          ∀ᵐ p ∂P, Tendsto (fun n ↦ periodicOrderedMarkedPoints (s n) (z n) (p.2 n)) atTop
            (𝓝 (poissonOrderedMarkedPoints p.1.1))

theorem bulkPeriodicNearestMarkedCoupling_of_radialMatching
    (hMatching : BulkPeriodicWholeLocationRadialMatching) : BulkPeriodicNearestMarkedCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz s
  obtain ⟨P, hTarget, hMatrix, hMatch⟩ :=
    hMatching δ hδ hδ' W L hW hL hN hScale z hz (fun k ↦ ball (0 : ℂ) k)
      (fun _ ↦ measurableSet_ball) (fun _ ↦ isBounded_ball) id (fun _ ↦ Subset.rfl)
  refine ⟨P, hTarget, hMatrix, ?_⟩
  let τ (p : WholeLocationCouplingSpace W L) := p.1.1
  let φ := MarkedPoissonSample.forgetLocations ∘ τ
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hφ : Measurable φ := MarkedPoissonSample.measurable_forgetLocations.comp hτ
  have hMap : P.map φ = PlanarPoissonSample.law := by
    unfold φ
    rw [← Measure.map_map MarkedPoissonSample.measurable_forgetLocations hτ, hTarget,
      MarkedPoissonSample.map_law_forgetLocations]
  have hRank := ae_of_ae_map hφ.aemeasurable (hMap.symm ▸ PlanarPoissonSample.ae_radialLabel_ranked)
  have hOrd := ae_of_ae_map hφ.aemeasurable
    (hMap.symm ▸ PlanarPoissonSample.ae_radialLabel_strictMono_and_range)
  have hAtoms := ae_of_ae_map hφ.aemeasurable
    (hMap.symm ▸ PlanarPoissonSample.ae_atoms_eq_sum_radialSpectralPoint)
  have hNorm := ae_of_ae_map hτ.aemeasurable (hTarget.symm ▸ MarkedPoissonSample.ae_distinct_label_norms)
  filter_upwards [hMatch, hRank, hOrd, hAtoms, hNorm] with p hp hR hO hA hQ
  apply tendsto_pi_nhds.mpr
  intro r
  apply tendsto_pi_nhds.mpr
  intro maximizer
  apply tendsto_pi_nhds.mpr
  intro b
  obtain ⟨k, hk⟩ := exists_nat_gt ‖(MarkedPoissonSample.nearestMarkedPoint (τ p) r).1‖
  obtain ⟨j, hj, hJ⟩ := MarkedPoissonSample.exists_nearestWindowLabel_eq (τ p) k r hR hO.1 hA hk
  have hInj := MarkedPoissonSample.injective_spectralWindowRadius_of_distinct_norms k (τ p) (ball (0 : ℂ) k) hQ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hp.2 k (ε / 2) (half_pos hε)] with n hn
  have h := dist_periodicNearestMarkedPoint_le_of_radialMatching (s n) (z n) (p.2 n) (τ p) hInj j hJ
    hn maximizer b
  rw [hj] at h
  exact h.trans_lt (half_lt_self hε)

def BulkPeriodicNearestMarkedLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
        (measurable_periodicOrderedMarkedPoints (s n) (z n))) atTop
          (𝓝 (observationLaw MarkedPoissonSample.law measurable_poissonOrderedMarkedPoints))

theorem bulkPeriodicNearestMarkedLaw_of_coupling (hCoupling : BulkPeriodicNearestMarkedCoupling) :
    BulkPeriodicNearestMarkedLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz s
  obtain ⟨P, hPoisson, hMatrix, hAlmost⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  let τ (p : WholeLocationCouplingSpace W L) := p.1.1
  let π n (p : WholeLocationCouplingSpace W L) := p.2 n
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hPoisson.symm ▸ inferInstance)
  let F n := periodicOrderedMarkedPoints (W := W n) (L := L n) (s n) (z n)
  let G := poissonOrderedMarkedPoints
  have hF n : Measurable (F n) := measurable_periodicOrderedMarkedPoints (s n) (z n)
  have hG : Measurable G := measurable_poissonOrderedMarkedPoints
  have hT := tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hF n).comp (hπ n)) (hG.comp hτ) hAlmost
  have hY n : observationLaw P ((hF n).comp (hπ n)) =
      observationLaw (matrixLaw (W n) (L n)) (hF n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (F n ∘ π n) = _
    rw [← Measure.map_map (hF n) (hπ n), hMatrix n]
    rfl
  have hZ : observationLaw P (hG.comp hτ) =
      observationLaw MarkedPoissonSample.law hG := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (G ∘ τ) = _
    rw [← Measure.map_map hG hτ, hPoisson]
    rfl
  simpa only [hY, hZ] using hT

end NHBandPoisson
