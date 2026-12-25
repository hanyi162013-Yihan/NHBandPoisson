module

public import NHBandPoisson.BlockProfileVagueMatching
public import NHBandPoisson.WeakObservationLawStability

/-! Joint full-sequence weak convergence of the block profiles,
barycenters and maximizing-block observations. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric TopologicalSpace
open scoped Topology

namespace NHBandPoisson

abbrev BlockProfileJointObservation :=
  BlockProfileObservation × (MarkedVagueSpectrum × MarkedVagueSpectrum)

instance : MetrizableSpace BlockProfileJointObservation := by
  have : PseudoMetrizableSpace BlockProfileObservation := inferInstance
  have : PseudoMetrizableSpace MarkedVagueSpectrum := inferInstance
  have : T2Space BlockProfileObservation := inferInstance
  have : T2Space MarkedVagueSpectrum := inferInstance
  have : MetrizableSpace BlockProfileObservation := PseudoMetrizableSpace.toMetrizableSpace
  have : MetrizableSpace MarkedVagueSpectrum := PseudoMetrizableSpace.toMetrizableSpace
  have : MetrizableSpace (MarkedVagueSpectrum × MarkedVagueSpectrum) := metrizableSpace_prod
  exact metrizableSpace_prod

instance : SecondCountableTopology BlockProfileJointObservation := by
  have : SecondCountableTopology BlockProfileObservation := inferInstance
  have : SecondCountableTopology MarkedVagueSpectrum := inferInstance
  have : SecondCountableTopology (MarkedVagueSpectrum × MarkedVagueSpectrum) := inferInstance
  infer_instance

instance : BorelSpace BlockProfileJointObservation := by
  have : SecondCountableTopology BlockProfileObservation := inferInstance
  have : SecondCountableTopology MarkedVagueSpectrum := inferInstance
  have : SecondCountableTopology (MarkedVagueSpectrum × MarkedVagueSpectrum) := inferInstance
  exact Prod.borelSpace

def periodicBlockProfileJointObservation {W L : ℕ} (s : ℝ) (z : ℂ) (A : BandMatrix W L) :
    BlockProfileJointObservation :=
  (periodicBlockProfileObservation s z A, periodicLocationPair s z A)

theorem measurable_periodicBlockProfileJointObservation {W L : ℕ} (s : ℝ) (z : ℂ) :
    Measurable (periodicBlockProfileJointObservation (W := W) (L := L) s z) :=
  (measurable_periodicBlockProfileObservation s z).prodMk (measurable_periodicLocationPair s z)

def markedPoissonBlockProfileJointObservation (x : MarkedPoissonSample.State) :
    BlockProfileJointObservation :=
  (MarkedPoissonSample.profileConfiguration x, markedPoissonLocationPair x)

theorem measurable_markedPoissonBlockProfileJointObservation :
    Measurable markedPoissonBlockProfileJointObservation :=
  MarkedPoissonSample.continuous_profileConfiguration.measurable.prodMk measurable_markedPoissonLocationPair

def wholeMarkedPoissonBlockProfileLaw : ProbabilityMeasure BlockProfileJointObservation :=
  observationLaw MarkedPoissonSample.law measurable_markedPoissonBlockProfileJointObservation

def BulkPhysicalBlockProfileWeakLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
        (measurable_periodicBlockProfileJointObservation (s n) (z n))) atTop
        (𝓝 wholeMarkedPoissonBlockProfileLaw)

theorem bulkPhysicalBlockProfileWeakLaw_of_coupling (hCoupling : BulkPhysicalBlockProfileCoupling) :
    BulkPhysicalBlockProfileWeakLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz s
  obtain ⟨P, hPoisson, hMatrix, hAlmost, hSub⟩ :=
    hCoupling δ hδ hδ' W L hW hL hN hScale z hz (fun k ↦ ball (0 : ℂ) k)
      (fun _ ↦ measurableSet_ball) (fun _ ↦ isBounded_ball) id (fun _ ↦ Set.Subset.rfl)
  have hP₀ : Measurable (fun p : WholeLocationCouplingSpace W L ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hP₀.aemeasurable).mp (hPoisson.symm ▸ inferInstance)
  let Y (n : ℕ) (p : WholeLocationCouplingSpace W L) :=
    periodicBlockProfileJointObservation (s n) (z n) (p.2 n)
  let Z (p : WholeLocationCouplingSpace W L) := markedPoissonBlockProfileJointObservation p.1.1
  have hPr (n : ℕ) : Measurable (fun p : WholeLocationCouplingSpace W L ↦ p.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  have hY (n : ℕ) : Measurable (Y n) :=
    (measurable_periodicBlockProfileJointObservation (s n) (z n)).comp (hPr n)
  have hZ : Measurable Z := measurable_markedPoissonBlockProfileJointObservation.comp hP₀
  have hYEq (n : ℕ) : observationLaw P (hY n) = observationLaw (matrixLaw (W n) (L n))
      (measurable_periodicBlockProfileJointObservation (s n) (z n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (periodicBlockProfileJointObservation (s n) (z n) ∘ (fun p ↦ p.2 n)) = _
    rw [← Measure.map_map (measurable_periodicBlockProfileJointObservation (s n) (z n)) (hPr n), hMatrix n]
    rfl
  have hZEq : observationLaw P hZ = wholeMarkedPoissonBlockProfileLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (markedPoissonBlockProfileJointObservation ∘ (fun p ↦ p.1.1)) = _
    rw [← Measure.map_map measurable_markedPoissonBlockProfileJointObservation hP₀, hPoisson]
    rfl
  simp_rw [← hYEq, ← hZEq]
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨φ, hφ, hMatch⟩ := hSub ψ hψ
  refine ⟨φ, tendsto_observationLaw_of_ae_tendsto P (fun n ↦ hY (ψ (φ n))) hZ ?_⟩
  filter_upwards [hMatch, hAlmost] with p hp hAS
  exact (tendsto_periodicBlockProfileObservation_of_matching (fun n ↦ p.2 (ψ (φ n)))
    (fun n ↦ s (ψ (φ n))) (fun n ↦ z (ψ (φ n))) p.1.1 hp).prodMk_nhds
      (hAS.comp (hψ.comp hφ.tendsto_atTop))

end NHBandPoisson
