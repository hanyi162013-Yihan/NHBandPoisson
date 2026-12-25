module

public import NHBandPoisson.PoissonSparseSwitchWindowLaw
public import NHBandPoisson.ObservationVariationWeakLimit

/-! With a finite total length, vanishing summed squared lengths,
and vanishing separation error, the whole aggregate mark process
converges in total variation to the corresponding finite Poisson law. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology BigOperators

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

def poissonSparseSwitchProbability {I : Type*} [Fintype I] (a r : I → ℝ) :
    ProbabilityMeasure (FiniteBorelObservation SegmentSwitchMark) :=
  observationLaw law (measurable_poissonSparseSwitchObservation a r)

theorem tendstoUniformly_poissonSparseSwitchWindowLaw
    {I : ℕ → Type*} [∀ n,Fintype (I n)] (a r : ∀ n,I n → ℝ) (R d : ℕ → ℝ)
    (hGeom : ∀ᶠ n in atTop, 0 ≤ R n ∧ 8*R n ≤ d n ∧
      (∀ i, 0 < r n i ∧ r n i ≤ R n ∧ 4*Real.pi*r n i ≤ 1/2) ∧
      ∀ i j, i ≠ j → d n ≤ dist (a n i) (a n j))
    (hSep : Tendsto (fun n ↦ (Fintype.card (I n):ℝ)*Real.exp (-(Real.pi*(d n)^2/16))) atTop (𝓝 0))
    (hQuad : Tendsto (fun n ↦ ∑ i,(r n i)^2) atTop (𝓝 0))
    (q : ℝ≥0) (hLength : Tendsto (fun n ↦ (∑ i,r n i)*(4/Real.pi)) atTop (𝓝 (q:ℝ))) :
    TendstoUniformly
      (fun n (B : {B : Set (FiniteBorelObservation SegmentSwitchMark) // MeasurableSet B}) ↦
        (law.map (poissonSparseSwitchObservation (a n) (r n))).real B.1)
      (fun B ↦ (aggregateSwitchMarkProbability q : Measure (FiniteBorelObservation SegmentSwitchMark)).real B.1)
      atTop := by
  let qₙ (n : ℕ) : ℝ≥0 := ∑ i,(r n i*(4/Real.pi)).toNNReal
  have hq : Tendsto (fun n ↦ (qₙ n:ℝ)) atTop (𝓝 (q:ℝ)) := by
    apply hLength.congr'
    filter_upwards [hGeom] with n hn
    simp only [qₙ,NNReal.coe_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.coe_toNNReal _ (mul_nonneg (hn.2.2.1 i).1.le (by positivity))]
  let c := 64*Real.exp 2*Real.pi^2+(4/Real.pi)^2
  have hQ : Tendsto (fun n ↦ |(qₙ n:ℝ)-(q:ℝ)|) atTop (𝓝 0) := by
    change Tendsto (abs ∘ fun n ↦ (qₙ n:ℝ)-(q:ℝ)) atTop (𝓝 0)
    simpa only [sub_self,abs_zero] using
      (continuous_abs.tendsto ((q:ℝ)-(q:ℝ))).comp (hq.sub tendsto_const_nhds)
  have hErr : Tendsto (fun n ↦
    2*((Fintype.card (I n):ℝ)*Real.exp (-(Real.pi*(d n)^2/16))) +
      c*(∑ i,(r n i)^2) + |(qₙ n:ℝ)-(q:ℝ)|) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((hSep.const_mul 2).add (hQuad.const_mul c)).add hQ
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hErr (Iio_mem_nhds hε),hGeom] with n hn hN B
  have hm := abs_poissonSparseSwitchLaw_sub_aggregate_le (a n) (r n) hN.1 hN.2.1
    (fun i ↦ ⟨(hN.2.2.1 i).1,(hN.2.2.1 i).2.1⟩) (fun i ↦ (hN.2.2.1 i).2.2) hN.2.2.2 B.2
  have hRate := abs_poissonIIDObservationProbability_sub_le_rate_difference (qₙ n) q
    (uniformSwitchFractionMarkProbability : Measure SegmentSwitchMark) B.2
  rw [Real.dist_eq,abs_sub_comm]
  refine ((abs_sub_le _ ((aggregateSwitchMarkProbability (qₙ n) : Measure _).real B.1) _).trans
    (add_le_add hm hRate)).trans_lt ?_
  change 2*((Fintype.card (I n):ℝ)*Real.exp (-(Real.pi*(d n)^2/16))) +
    c*(∑ i,(r n i)^2) + |(qₙ n:ℝ)-(q:ℝ)| < ε at hn
  simpa only [c,mul_assoc] using hn

theorem tendsto_poissonSparseSwitchProbability
    {I : ℕ → Type*} [∀ n,Fintype (I n)] (a r : ∀ n,I n → ℝ) (R d : ℕ → ℝ)
    (hGeom : ∀ᶠ n in atTop, 0 ≤ R n ∧ 8*R n ≤ d n ∧
      (∀ i, 0 < r n i ∧ r n i ≤ R n ∧ 4*Real.pi*r n i ≤ 1/2) ∧
      ∀ i j, i ≠ j → d n ≤ dist (a n i) (a n j))
    (hSep : Tendsto (fun n ↦ (Fintype.card (I n):ℝ)*Real.exp (-(Real.pi*(d n)^2/16))) atTop (𝓝 0))
    (hQuad : Tendsto (fun n ↦ ∑ i,(r n i)^2) atTop (𝓝 0))
    (q : ℝ≥0) (hLength : Tendsto (fun n ↦ (∑ i,r n i)*(4/Real.pi)) atTop (𝓝 (q:ℝ))) :
    Tendsto (fun n ↦ poissonSparseSwitchProbability (a n) (r n)) atTop
      (𝓝 (aggregateSwitchMarkProbability q)) := by
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation _ (fun _ ↦ aggregateSwitchMarkProbability q)
    _ tendsto_const_nhds
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_poissonSparseSwitchWindowLaw a r R d hGeom hSep hQuad q hLength) ε hε] with n hn B hB
  change |(law.map (poissonSparseSwitchObservation (a n) (r n))).real B -
    (aggregateSwitchMarkProbability q : Measure (FiniteBorelObservation SegmentSwitchMark)).real B| < ε
  simpa only [Real.dist_eq,abs_sub_comm] using hn ⟨B,hB⟩

end NHBandPoisson.PlanarPoissonSample
