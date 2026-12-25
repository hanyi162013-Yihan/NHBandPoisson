module

public import NHBandPoisson.MarkedPoissonAnchorBinomial
public import NHBandPoisson.UniformConditionedBorelCounts

/-! Conditional sampled location counts in the finite Gaussian model
converge in total variation to the Poisson binomial thinning law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem tendstoUniformly_conditionedProjectedLaw_of_variation
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (P : ℕ → Measure Ω) (Q : Measure Ω) [IsFiniteMeasure Q]
    {E : Set Ω} (hE : MeasurableSet E) (hQ : 0 < Q.real E) {F : Ω → X} (hF : Measurable F)
    (hVar : TendstoUniformly (fun n D ↦ (P n).real D) (fun D ↦ Q.real D) atTop) :
    (∀ᶠ n in atTop, 0 < (P n).real E) ∧
      TendstoUniformly (fun n D ↦ ((cond (P n) E).map F).real D)
        (fun D ↦ ((cond Q E).map F).real D) atTop := by
  have hVar' : TendstoUniformlyOn (fun n (p : Unit × Set Ω) ↦ (P n).real p.2)
      (fun p ↦ Q.real p.2) atTop ((univ : Set Unit) ×ˢ univ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact (Metric.tendstoUniformly_iff.mp hVar ε hε).mono fun _ hn p _ ↦ hn p.2
  obtain ⟨hPos, hT⟩ := tendstoUniformlyOn_conditionedProjectedLaw_of_variation
    (fun n (_ : Unit) ↦ P n) Q univ hE hQ hF hVar'
  refine ⟨hPos.mono (fun _ h ↦ h () (mem_univ _)), ?_⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  exact (Metric.tendstoUniformlyOn_iff.mp hT ε hε).mono fun _ hn D ↦ hn ((), D) ⟨mem_univ _, mem_univ _⟩

theorem map_cond_readout_comp
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) {G : Ω → X} (hG : Measurable G) {F : X → Y} (hF : Measurable F)
    {E : Set X} (hE : MeasurableSet E) :
    (cond P (G ⁻¹' E)).map (F ∘ G) = (cond (P.map G) E).map F := by
  rw [← Measure.map_map hF hG, cond_map_of_measurePreserving ⟨hG, rfl⟩ hE]

def BulkPeriodicSampledAnchorBinomialLimit : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ {B : Set ℂ}, MeasurableSet B → Bornology.IsBounded B → 0 < volume.real B →
      ∀ {T : Set ℝ}, MeasurableSet T → Bornology.IsBounded T → uniformBlockLocationLaw (frontier T) = 0 →
        ∀ (b : Bool) (m : ℕ),
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          let μ n := fullOrientedLineAnchorLaw (W n) (L n)
          let E n := {p : FullAnchorInput (W n) (L n) | scaledBandWindowCount (s n) (z n) B p.1 = m}
          (∀ᶠ n in atTop, 0 < (μ n).real (E n)) ∧
            TendstoUniformly (fun n D ↦
              ((cond (μ n) (E n)).map (periodicSampledAnchorRectangleCount b (s n) (z n) B T)).real D)
              (fun D ↦ (binomial m (MarkedPoissonSample.locationProbability T)).real D) atTop

theorem bulkPeriodicSampledAnchorBinomialLimit_of_rectangleLaw
    (hLaw : BulkPeriodicSampledAnchorRectangleConditionedLaw) : BulkPeriodicSampledAnchorBinomialLimit := by
  intro δ hδ hδ' W L hW hL hN hS z hz B hB hBb hArea T hT hTb hFront b m
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let A : Fin 1 → Set ℂ := fun _ ↦ B
  let R : Fin 1 → Set ℝ := fun _ ↦ T
  let o : Fin 1 → Bool := fun _ ↦ b
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let U n := periodicSampledAnchorRectangleLabels (W := W n) (L := L n) (s n) (z n) A R o
  let V := poissonSampledAnchorRectangleLabels A R o
  let P n := (μ n).map (U n)
  let Q := MarkedPoissonSample.law.map V
  let E : Set (SampledAnchorRectangleLabels 1) := {k | (k 0).1 = m}
  let F (k : SampledAnchorRectangleLabels 1) := (k 0).2
  have hU n : Measurable (U n) :=
    measurable_periodicSampledAnchorRectangleLabels (s n) (z n) o (fun _ ↦ hB) (fun _ ↦ hT)
  have hV : Measurable V := measurable_poissonSampledAnchorRectangleLabels o (fun _ ↦ hB) (fun _ ↦ hT)
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hF : Measurable F := Measurable.of_discrete
  have hPre : V ⁻¹' E = {x | MarkedPoissonSample.spectralWindowCount B x = m} := rfl
  have hEvent : Q.real E = (poissonMeasure (volume B).toNNReal).real {m} := by
    change (MarkedPoissonSample.law.map V E).toReal = _
    rw [Measure.map_apply hV hE, hPre]
    exact MarkedPoissonSample.real_spectralWindowCountEvent hB hBb m
  have hPos : 0 < Q.real E := hEvent ▸ poissonMeasure_real_singleton_pos m (by exact_mod_cast hArea)
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have hVar : TendstoUniformly (fun n D ↦ (P n).real D) (fun D ↦ Q.real D) atTop :=
    (hLaw δ hδ hδ' W L hW hL hN hS z hz 1 A R o
      (fun _ ↦ hB) (fun _ ↦ hBb) (fun _ ↦ hT) (fun _ ↦ hTb) (fun _ ↦ hFront)).1
  obtain ⟨hPositive, hLimit⟩ := tendstoUniformly_conditionedProjectedLaw_of_variation P Q hE hPos hF hVar
  have hSource n : (cond (P n) E).map F =
      (cond (μ n) {p | scaledBandWindowCount (s n) (z n) B p.1 = m}).map
        (periodicSampledAnchorRectangleCount b (s n) (z n) B T) :=
    (map_cond_readout_comp (μ n) (hU n) hF hE).symm
  have hTarget : (cond Q E).map F = binomial m (MarkedPoissonSample.locationProbability T) := by
    rw [← map_cond_readout_comp MarkedPoissonSample.law hV hF hE, hPre]
    exact MarkedPoissonSample.map_cond_markedRectangleCount_eq_binomial b hB hBb hArea hT m
  refine ⟨?_, ?_⟩
  · filter_upwards [hPositive] with n hn
    change 0 < ((μ n).map (U n) E).toReal at hn
    rw [Measure.map_apply (hU n) hE] at hn
    exact hn
  · simpa only [hSource, hTarget] using hLimit

end NHBandPoisson
