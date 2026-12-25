module

public import NHBandPoisson.PeriodicSampledAnchorRectangleCoupling
public import NHBandPoisson.ObservationCouplingConditionedLabels

/-! Spectral and sampled-anchor rectangle counts jointly converge in
total variation, and can condition the ordered and vague profile limit. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

abbrev SampledAnchorRectangleLabels (q : ℕ) := Fin q → ℕ × ℕ

instance (q : ℕ) : BorelSpace (SampledAnchorProfileJointObservation × SampledAnchorRectangleLabels q) := by
  have : SecondCountableTopology SampledAnchorProfileJointObservation := inferInstance
  have : SecondCountableTopology (SampledAnchorRectangleLabels q) := inferInstance
  infer_instance

def periodicSampledAnchorRectangleLabels {W L q : ℕ} [NeZero L]
    (s : ℝ) (z : ℂ) (B : Fin q → Set ℂ) (T : Fin q → Set ℝ) (b : Fin q → Bool)
    (p : FullAnchorInput W L) : SampledAnchorRectangleLabels q :=
  fun i ↦ (scaledBandWindowCount s z (B i) p.1, periodicSampledAnchorRectangleCount (b i) s z (B i) (T i) p)

theorem measurable_periodicSampledAnchorRectangleLabels {W L q : ℕ} [NeZero L]
    (s : ℝ) (z : ℂ) {B : Fin q → Set ℂ} {T : Fin q → Set ℝ} (b : Fin q → Bool)
    (hB : ∀ i, MeasurableSet (B i)) (hT : ∀ i, MeasurableSet (T i)) :
    Measurable (periodicSampledAnchorRectangleLabels (W := W) (L := L) s z B T b) :=
  Measurable.of_eval fun i ↦ ((measurable_scaledBandWindowCount s z (hB i)).comp measurable_fst).prodMk
    (measurable_periodicSampledAnchorRectangleCount (b i) s z (hB i) (hT i))

def poissonSampledAnchorRectangleLabels {q : ℕ} (B : Fin q → Set ℂ) (T : Fin q → Set ℝ) (b : Fin q → Bool)
    (x : MarkedPoissonSample.State) : SampledAnchorRectangleLabels q :=
  fun i ↦ (MarkedPoissonSample.spectralWindowCount (B i) x,
    markedVagueCount (orientedSpectralWindow (b i) (B i) (T i)) (MarkedPoissonSample.configuration x))

theorem measurable_poissonSampledAnchorRectangleLabels {q : ℕ}
    {B : Fin q → Set ℂ} {T : Fin q → Set ℝ} (b : Fin q → Bool)
    (hB : ∀ i, MeasurableSet (B i)) (hT : ∀ i, MeasurableSet (T i)) :
    Measurable (poissonSampledAnchorRectangleLabels B T b) :=
  Measurable.of_eval fun i ↦ (MarkedPoissonSample.measurable_spectralWindowCount (hB i)).prodMk
    ((measurable_markedVagueCount (measurableSet_orientedSpectralWindow (b i) (hB i) (hT i))).comp
      MarkedPoissonSample.continuous_configuration.measurable)

def BulkPeriodicSampledAnchorRectangleConditionedLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ (q : ℕ) (B : Fin q → Set ℂ) (T : Fin q → Set ℝ) (b : Fin q → Bool)
        (hB : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
        ∀ hT : (∀ i, MeasurableSet (T i)), (∀ i, Bornology.IsBounded (T i)) →
        (∀ i, uniformBlockLocationLaw (frontier (T i)) = 0) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
        let U n := periodicSampledAnchorRectangleLabels (W := W n) (L := L n) (s n) (z n) B T b
        let V := poissonSampledAnchorRectangleLabels B T b
        let μ n := fullOrientedLineAnchorLaw (W n) (L n)
        let ν := MarkedPoissonSample.law
        TendstoUniformly (fun n D ↦ ((μ n).map (U n)).real D) (fun D ↦ (ν.map V).real D) atTop ∧
          ∀ (D : Set (SampledAnchorRectangleLabels q)), 0 < ν.real (V ⁻¹' D) →
            (∀ᶠ n in atTop, 0 < (μ n).real (U n ⁻¹' D)) ∧
              Tendsto (fun n ↦ conditionedObservationLaw (μ n)
                ((measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)).prodMk
                  (measurable_periodicSampledAnchorRectangleLabels (s n) (z n) b hB hT)) (U n ⁻¹' D)) atTop
                (𝓝 (conditionedObservationLaw ν (measurable_poissonSampledAnchorProfileJointObservation.prodMk
                  (measurable_poissonSampledAnchorRectangleLabels b hB hT)) (V ⁻¹' D)))

theorem bulkPeriodicSampledAnchorRectangleConditionedLaw_of_coupling
    (hCoupling : BulkPeriodicSampledAnchorRectangleCoupling) :
    BulkPeriodicSampledAnchorRectangleConditionedLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz q B T b hB hBb hT hTb hFront
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let B' (i : ℕ) := if h : i < q then B ⟨i, h⟩ else ∅
  let T' (i : ℕ) := if h : i < q then T ⟨i, h⟩ else ∅
  let b' (i : ℕ) := if h : i < q then b ⟨i, h⟩ else false
  have hB' (i : ℕ) : MeasurableSet (B' i) := by unfold B'; split <;> simp [hB]
  have hBb' (i : ℕ) : Bornology.IsBounded (B' i) := by unfold B'; split <;> simp [hBb]
  have hT' (i : ℕ) : MeasurableSet (T' i) := by unfold T'; split <;> simp [hT]
  have hTb' (i : ℕ) : Bornology.IsBounded (T' i) := by unfold T'; split <;> simp [hTb]
  have hFront' (i : ℕ) : uniformBlockLocationLaw (frontier (T' i)) = 0 := by
    unfold T'
    split <;> simp [hFront]
  obtain ⟨P, hTarget, hMatrices, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz B' T' b'
    hB' hBb' hT' hTb' hFront'
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  let π n (p : FullAnchorCouplingSpace W L) := p.2 n
  have hτ : MeasurePreserving τ P ν := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hMatrices n⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let F n := periodicSampledAnchorProfileJointObservation (W := W n) (L := L n) (s n) (z n)
  let G := poissonSampledAnchorProfileJointObservation
  let U n := periodicSampledAnchorRectangleLabels (W := W n) (L := L n) (s n) (z n) B T b
  let V := poissonSampledAnchorRectangleLabels B T b
  have hF n : Measurable (F n) := measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)
  have hG : Measurable G := measurable_poissonSampledAnchorProfileJointObservation
  have hU n : Measurable (U n) := measurable_periodicSampledAnchorRectangleLabels (s n) (z n) b hB hT
  have hV : Measurable V := measurable_poissonSampledAnchorRectangleLabels b hB hT
  have hEq : ∀ᵐ p ∂P, ∀ᶠ n in atTop, U n (π n p) = V (τ p) := by
    filter_upwards [hAS] with p hp
    have hEach (i : Fin q) : ∀ᶠ n in atTop, U n (π n p) i = V (τ p) i := by
      filter_upwards [hp.2 i.val] with n hn
      apply Prod.ext
      · simpa only [U, V, periodicSampledAnchorRectangleLabels, poissonSampledAnchorRectangleLabels, π, τ,
          B', dite_eq_left i.isLt, Fin.eta] using hn.1
      · simpa only [U, V, periodicSampledAnchorRectangleLabels, poissonSampledAnchorRectangleLabels, π, τ,
          B', T', b', dite_eq_left i.isLt, Fin.eta] using hn.2
    exact ((Filter.eventually_all).mpr hEach).mono fun _ hn ↦ funext hn
  refine ⟨tendstoUniformly_labelLaw_of_ae_eventually_eq P μ ν hπ hτ hU hV hEq, ?_⟩
  intro D hPos
  exact tendsto_conditionedObservation_with_discreteLabel_of_coupling P μ ν hπ hτ hF hG hU hV
    (by filter_upwards [hAS, hEq] with p hp hE; exact ⟨hp.1, hE⟩) D hPos

end NHBandPoisson
