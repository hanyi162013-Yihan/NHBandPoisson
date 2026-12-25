module

public import NHBandPoisson.IndependentEmpiricalWeakLimit
public import Mathlib.Probability.Independence.InfinitePi

/-! A compact embedding yields the almost-sure empirical limit in a
second-countable metrizable space, using the open-set part of Portmanteau. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_of_probabilityMeasure_map_embedding {X K : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [HasOuterApproxClosed K]
    {e : X → K} (he : IsEmbedding e) {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (hT : Tendsto (fun n ↦ observationLaw (P n : Measure X) he.continuous.measurable) atTop
      (𝓝 (observationLaw (Q : Measure X) he.continuous.measurable))) :
    Tendsto P atTop (𝓝 Q) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  obtain ⟨V, hV, rfl⟩ := he.isInducing.isOpen_iff.mp hG
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT hV
  have hMap (R : ProbabilityMeasure X) :
      (observationLaw (R : Measure X) he.continuous.measurable : Measure K) V =
        (R : Measure X) (e ⁻¹' V) :=
    Measure.map_apply he.continuous.measurable hV.measurableSet
  simp_rw [hMap] at h
  exact h

theorem ae_tendsto_empiricalObservationLaw_of_metrizable
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → X)
    (hY : ∀ n, Measurable (Y n)) (hInd : iIndepFun Y μ)
    {Q : ProbabilityMeasure X} (hQ : Tendsto (fun n ↦ observationLaw μ (hY n)) atTop (𝓝 Q)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empiricalObservationLaw (fun i ↦ Y i ω) n) atTop (𝓝 Q) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨e, he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let K := ℕ → Set.Icc (0 : ℝ) 1
  let D := TopologicalSpace.denseSeq C(K, ℝ)
  let G (j : ℕ) := (BoundedContinuousFunction.mkOfCompact (D j)).compContinuous ⟨e, he.continuous⟩
  have hObs (j : ℕ) : ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ ∫ p, D j (e p) ∂empiricalObservationLaw (fun i ↦ Y i ω) n) atTop (𝓝 (∫ p, D j (e p) ∂Q)) :=
    ae_tendsto_integral_empiricalObservationLaw μ Y hY hInd hQ (G j)
  filter_upwards [ae_all_iff.mpr hObs] with ω hω
  let P n := empiricalObservationLaw (fun i ↦ Y i ω) n
  apply tendsto_of_probabilityMeasure_map_embedding he
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  let f : C(K, ℝ) := g.toContinuousMap
  have hMap (R : ProbabilityMeasure X) :
      (∫ p, g p ∂observationLaw (R : Measure X) he.continuous.measurable) = ∫ p, f (e p) ∂R :=
    integral_map he.continuous.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable
  simp_rw [hMap]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq C(K, ℝ)) f (ε / 3) (by positivity)
  have hf : ‖D j - f‖ < ε / 3 := by
    rw [← dist_eq_norm, dist_comm]
    exact hj
  filter_upwards [(Metric.tendsto_nhds.mp (hω j)) (ε / 3) (by positivity)] with n hn
  have h₁ := abs_integral_compactEmbedding_sub_le (P n) he.continuous f (D j)
  have h₂ := abs_integral_compactEmbedding_sub_le Q he.continuous (D j) f
  rw [norm_sub_rev] at h₁
  rw [Real.dist_eq] at hn ⊢
  change |(∫ p, f (e p) ∂P n) - (∫ p, f (e p) ∂Q)| < ε
  exact ((abs_sub_le _ (∫ p, D j (e p) ∂P n) _).trans
    (add_le_add le_rfl (abs_sub_le _ (∫ p, D j (e p) ∂Q) _))).trans_lt (by linarith only [h₁, h₂, hf, hn])

theorem ae_tendsto_empirical_of_infinitePi
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : ∀ n, Ω n → X) (hF : ∀ n, Measurable (F n))
    {Q : ProbabilityMeasure X} (hQ : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 Q)) :
    ∀ᵐ p ∂Measure.infinitePi μ,
      Tendsto (fun n ↦ empiricalObservationLaw (fun i ↦ F i (p i)) n) atTop (𝓝 Q) := by
  let P := Measure.infinitePi μ
  let G (n : ℕ) (p : ∀ i, Ω i) := F n (p n)
  have hG n : Measurable (G n) := (hF n).comp (measurable_pi_apply n)
  have hLaw n : observationLaw P (hG n) = observationLaw (μ n) (hF n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (F n ∘ fun p ↦ p n) = (μ n).map (F n)
    rw [← Measure.map_map (hF n) (measurable_pi_apply n), Measure.infinitePi_map_eval]
  apply ae_tendsto_empiricalObservationLaw_of_metrizable P G hG (iIndepFun_infinitePi hF)
  simpa only [hLaw] using hQ

end NHBandPoisson
