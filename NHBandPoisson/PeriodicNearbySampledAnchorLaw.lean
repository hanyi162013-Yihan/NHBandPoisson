module

public import NHBandPoisson.PeriodicSampledAnchorRecentering

/-! At fixed offsets in unfolded coordinates, the whole-plane
observations are translates of one common marked Poisson sample. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

abbrev NearbySampledAnchorObservation (I : Type u) := I → SampledAnchorProfileObservation

instance (I : Type u) [Countable I] : BorelSpace (NearbySampledAnchorObservation I) := by
  have : SecondCountableTopology SampledAnchorProfileObservation := inferInstance
  infer_instance

def nearbyPeriodicSampledAnchorObservation {I : Type u} {W L : ℕ} [NeZero L]
    (s : ℝ) (z : ℂ) (a : I → ℂ) (p : FullAnchorInput W L) : NearbySampledAnchorObservation I :=
  fun i ↦ periodicSampledAnchorProfileObservation s (z + a i / (s : ℂ)) p

theorem measurable_nearbyPeriodicSampledAnchorObservation {I : Type u} {W L : ℕ} [NeZero L]
    (s : ℝ) (z : ℂ) (a : I → ℂ) :
    Measurable (nearbyPeriodicSampledAnchorObservation (W := W) (L := L) s z a) :=
  Measurable.of_eval fun i ↦ measurable_periodicSampledAnchorProfileObservation s (z + a i / (s : ℂ))

def nearbyPoissonSampledAnchorObservation {I : Type u} (a : I → ℂ) (x : MarkedPoissonSample.State) :
    NearbySampledAnchorObservation I :=
  fun i ↦ translateSampledAnchorProfileObservation (a i) (MarkedPoissonSample.sampledAnchorProfileConfiguration x)

theorem continuous_nearbyPoissonSampledAnchorObservation {I : Type u} (a : I → ℂ) :
    Continuous (nearbyPoissonSampledAnchorObservation a) :=
  continuous_pi fun i ↦ (continuous_translateSampledAnchorProfileObservation (a i)).comp
    MarkedPoissonSample.continuous_sampledAnchorProfileConfiguration

def BulkPeriodicNearbySampledAnchorCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ (I : Type u) (a : I → ℂ),
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      ∃ P : Measure (FullAnchorCouplingSpace W L),
        P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law ∧
          (∀ n, P.map (fun p ↦ p.2 n) = fullOrientedLineAnchorLaw (W n) (L n)) ∧
          ∀ᵐ p ∂P, Tendsto (fun n ↦ nearbyPeriodicSampledAnchorObservation (s n) (z n) a (p.2 n)) atTop
            (𝓝 (nearbyPoissonSampledAnchorObservation a p.1.1))

theorem bulkPeriodicNearbySampledAnchorCoupling_of_joint
    (hCoupling : BulkPeriodicSampledAnchorProfileJointCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0, ∀ W : ℕ, 1 ≤ W →
      ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkPeriodicNearbySampledAnchorCoupling.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale z hz I a
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  obtain ⟨c, hc, hBound⟩ := hLower δ hδ hδ'
  have hS n : s n ≠ 0 := by
    have hSize : 0 < (((W n * L n : ℕ) : ℝ)) := by
      exact_mod_cast Nat.mul_pos (hW n) ((by decide : 0 < 4).trans_le (hL n))
    exact (Real.sqrt_pos_of_pos (mul_pos hSize (hc.trans_le (hBound (W n) (hW n) (z n) (hz n))))).ne'
  obtain ⟨P, hPoisson, hMatrix, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  refine ⟨P, hPoisson, hMatrix, ?_⟩
  filter_upwards [hAS] with p hp
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun n ↦ periodicSampledAnchorProfileObservation (s n) (z n + a i / (s n : ℂ)) (p.2 n))
    atTop (𝓝 (translateSampledAnchorProfileObservation (a i)
      (MarkedPoissonSample.sampledAnchorProfileConfiguration p.1.1)))
  simp_rw [fun n ↦ periodicSampledAnchorProfileObservation_recenter (s n) (hS n) (z n) (a i) (p.2 n)]
  exact (continuous_translateSampledAnchorProfileObservation (a i)).continuousAt.tendsto.comp hp.snd_nhds

def BulkPeriodicNearbySampledAnchorLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ (I : Type u) [Countable I] (a : I → ℂ),
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
        (measurable_nearbyPeriodicSampledAnchorObservation (s n) (z n) a)) atTop
        (𝓝 (observationLaw MarkedPoissonSample.law (continuous_nearbyPoissonSampledAnchorObservation a).measurable))

theorem bulkPeriodicNearbySampledAnchorLaw_of_coupling (hCoupling : BulkPeriodicNearbySampledAnchorCoupling.{u}) :
    BulkPeriodicNearbySampledAnchorLaw.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale z hz I _ a
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  obtain ⟨P, hPoisson, hMatrix, hT⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz I a
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  let π n (p : FullAnchorCouplingSpace W L) := p.2 n
  let F n := nearbyPeriodicSampledAnchorObservation (W := W n) (L := L n) (s n) (z n) a
  let G := nearbyPoissonSampledAnchorObservation a
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hF n : Measurable (F n) := measurable_nearbyPeriodicSampledAnchorObservation (s n) (z n) a
  have hG : Measurable G := (continuous_nearbyPoissonSampledAnchorObservation a).measurable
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
