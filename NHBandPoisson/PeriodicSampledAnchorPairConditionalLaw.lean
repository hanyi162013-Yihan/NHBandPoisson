module

public import NHBandPoisson.PeriodicSampledAnchorPairBorelCoupling
public import NHBandPoisson.ObservationCouplingConditionedLabels

/-! General marked Borel window vectors converge in total variation
to their explicit Poisson membership-cell model. These same counts
can condition both the ordered and the vague profile observation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def periodicSampledAnchorPairCountVector {W L q : ℕ} [NeZero L] (b : Fin q → Bool)
    (s : ℝ) (z : ℂ) (D : Fin q → Set (ℂ × ℝ)) (p : FullAnchorInput W L) : Fin q → ℕ :=
  fun i ↦ periodicSampledAnchorPairCount (b i) s z (D i) p

theorem measurable_periodicSampledAnchorPairCountVector {W L q : ℕ} [NeZero L] (b : Fin q → Bool)
    (s : ℝ) (z : ℂ) {D : Fin q → Set (ℂ × ℝ)} (hD : ∀ i, MeasurableSet (D i)) :
    Measurable (periodicSampledAnchorPairCountVector (W := W) (L := L) b s z D) :=
  Measurable.of_eval fun i ↦ measurable_periodicSampledAnchorPairCount (b i) s z (hD i)

def poissonSampledAnchorPairCountVector {q : ℕ} (b : Fin q → Bool)
    (D : Fin q → Set (ℂ × ℝ)) (x : MarkedPoissonSample.State) : Fin q → ℕ :=
  fun i ↦ MarkedPoissonSample.orientedPairCount (b i) (D i) x

theorem measurable_poissonSampledAnchorPairCountVector {q : ℕ} (b : Fin q → Bool)
    {D : Fin q → Set (ℂ × ℝ)} (hD : ∀ i, MeasurableSet (D i)) :
    Measurable (poissonSampledAnchorPairCountVector b D) :=
  Measurable.of_eval fun i ↦ MarkedPoissonSample.measurable_orientedPairCount (b i) (hD i)

def BulkPeriodicSampledAnchorPairConditionalLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ (q : ℕ) (b : Fin q → Bool) (R : Fin q → ℝ) (D : Fin q → Set (ℂ × ℝ)),
        (∀ i, 0 ≤ R i) → ∀ hD : (∀ i, MeasurableSet (D i)),
        (∀ i, D i ⊆ closedBall (0 : ℂ) (R i) ×ˢ univ) →
        (∀ i, ∀ᵐ w ∂(volume : Measure ℂ), uniformBlockLocationLaw (frontier (Prod.mk w ⁻¹' D i)) = 0) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
        let U n := periodicSampledAnchorPairCountVector (W := W n) (L := L n) b (s n) (z n) D
        let V := poissonSampledAnchorPairCountVector b D
        let μ n := fullOrientedLineAnchorLaw (W n) (L n)
        let ν := MarkedPoissonSample.law
        let Q := MarkedPoissonSample.pairMembershipCountLaw D
        TendstoUniformly (fun n E ↦ ((μ n).map (U n)).real E) (fun E ↦ Q.real E) atTop ∧
          ∀ (E : Set (Fin q → ℕ)), 0 < Q.real E →
            (∀ᶠ n in atTop, 0 < (μ n).real (U n ⁻¹' E)) ∧
              Tendsto (fun n ↦ conditionedObservationLaw (μ n)
                ((measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)).prodMk
                  (measurable_periodicSampledAnchorPairCountVector b (s n) (z n) hD)) (U n ⁻¹' E)) atTop
                (𝓝 (conditionedObservationLaw ν (measurable_poissonSampledAnchorProfileJointObservation.prodMk
                  (measurable_poissonSampledAnchorPairCountVector b hD)) (V ⁻¹' E)))

theorem bulkPeriodicSampledAnchorPairConditionalLaw_of_coupling
    (hCoupling : BulkPeriodicSampledAnchorPairBorelCoupling) : BulkPeriodicSampledAnchorPairConditionalLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz q b R D hR hD hSub hFront
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let b' (i : ℕ) := if h : i < q then b ⟨i, h⟩ else false
  let R' (i : ℕ) := if h : i < q then R ⟨i, h⟩ else 0
  let D' (i : ℕ) := if h : i < q then D ⟨i, h⟩ else ∅
  have hR' i : 0 ≤ R' i := by unfold R'; split <;> simp [hR]
  have hD' i : MeasurableSet (D' i) := by unfold D'; split <;> simp [hD]
  have hSub' i : D' i ⊆ closedBall (0 : ℂ) (R' i) ×ˢ univ := by
    by_cases hi : i < q
    · simpa [D', R', hi] using hSub ⟨i, hi⟩
    · simp [D', hi]
  have hFront' i : ∀ᵐ w ∂(volume : Measure ℂ), uniformBlockLocationLaw (frontier (Prod.mk w ⁻¹' D' i)) = 0 := by
    by_cases hi : i < q
    · simpa [D', hi] using hFront ⟨i, hi⟩
    · simp [D', hi]
  obtain ⟨P, hTarget, hFull, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz b' R' D'
    hR' hD' hSub' hFront'
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  let π n (p : FullAnchorCouplingSpace W L) := p.2 n
  have hτ : MeasurePreserving τ P ν := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let F n := periodicSampledAnchorProfileJointObservation (W := W n) (L := L n) (s n) (z n)
  let G := poissonSampledAnchorProfileJointObservation
  let U n := periodicSampledAnchorPairCountVector (W := W n) (L := L n) b (s n) (z n) D
  let V := poissonSampledAnchorPairCountVector b D
  let B := ⋃ i, closedBall (0 : ℂ) (R i)
  have hB : MeasurableSet B := MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall
  have hBb : Bornology.IsBounded B := Bornology.isBounded_iUnion.mpr fun _ ↦ isBounded_closedBall
  have hVlaw : ν.map V = MarkedPoissonSample.pairMembershipCountLaw D :=
    MarkedPoissonSample.orientedPairCountVectorLaw_eq_membership b hD hB hBb
      (fun i p hp ↦ ⟨mem_iUnion.mpr ⟨i, (hSub i hp).1⟩, mem_univ _⟩)
  have hF n : Measurable (F n) := measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)
  have hG : Measurable G := measurable_poissonSampledAnchorProfileJointObservation
  have hU n : Measurable (U n) := measurable_periodicSampledAnchorPairCountVector b (s n) (z n) hD
  have hV : Measurable V := measurable_poissonSampledAnchorPairCountVector b hD
  have hEq : ∀ᵐ p ∂P, ∀ᶠ n in atTop, U n (π n p) = V (τ p) := by
    filter_upwards [hAS] with p hp
    have hEvery (i : Fin q) : ∀ᶠ n in atTop, U n (π n p) i = V (τ p) i := by
      filter_upwards [hp.2 i.val] with n hn
      simpa only [U, V, periodicSampledAnchorPairCountVector, poissonSampledAnchorPairCountVector,
        π, τ, b', D', dite_eq_left i.isLt, Fin.eta] using hn
    exact ((Filter.eventually_all).mpr hEvery).mono fun _ h ↦ funext h
  have hVar := tendstoUniformly_labelLaw_of_ae_eventually_eq P μ ν hπ hτ hU hV hEq
  rw [hVlaw] at hVar
  refine ⟨hVar, ?_⟩
  intro E hPos
  have hPre : ν.real (V ⁻¹' E) = (MarkedPoissonSample.pairMembershipCountLaw D).real E := by
    change (ν (V ⁻¹' E)).toReal = _
    rw [← Measure.map_apply hV MeasurableSet.of_discrete, hVlaw]
    rfl
  exact tendsto_conditionedObservation_with_discreteLabel_of_coupling P μ ν hπ hτ hF hG hU hV
    (by filter_upwards [hAS, hEq] with p hp hE; exact ⟨hp.1, hE⟩) E (hPre.symm ▸ hPos)

end NHBandPoisson
