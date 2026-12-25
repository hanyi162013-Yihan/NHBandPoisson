module

public import NHBandPoisson.PoissonPrescribedTraceLimit

/-! Uniform convergence of bounded continuous spectral tests for
all bulk centers and admissible prescribed traces at each size. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace NHBandPoisson

theorem eventually_forall_mem_of_forall_sequences {X : Type*}
    {D : ℕ → Set X} (hD : ∀ n, (D n).Nonempty) {p : ℕ → X → Prop}
    (h : ∀ x : ℕ → X, (∀ n, x n ∈ D n) → ∀ᶠ n in atTop, p n (x n)) :
    ∀ᶠ n in atTop, ∀ x ∈ D n, p n x := by
  classical
  by_contra hNot
  have hFreq := not_eventually.mp hNot
  have hSelect (n : ℕ) :
      ∃ x ∈ D n, (¬ ∀ a ∈ D n, p n a) → ¬ p n x := by
    by_cases hn : ∃ a ∈ D n, ¬ p n a
    · obtain ⟨a,ha,hp⟩ := hn
      exact ⟨a,ha,fun _ ↦ hp⟩
    · obtain ⟨a,ha⟩ := hD n
      exact ⟨a,ha,fun hn' ↦ (hn' fun a' ha' ↦ not_not.mp fun ha'' ↦ hn ⟨a',ha',ha''⟩).elim⟩
  choose x hx hBad using hSelect
  exact ((hFreq.and_eventually (h x hx)).mono fun n hn ↦ hBad n hn.1 hn.2)
    (Eventually.of_forall fun _ ↦ not_false)

def PrescribedTraceDomain (W L : ℕ) (δ R : ℝ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ bulk δ ∧ ‖(Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W p.1):ℂ)*p.2‖ ≤ R}

theorem prescribedTraceDomain_nonempty {W L : ℕ} {δ R : ℝ} (hδ : δ ≤ 1) (hR : 0 ≤ R) :
    (PrescribedTraceDomain W L δ R).Nonempty := by
  refine ⟨(0,0),?_,?_⟩
  · change ‖(0:ℂ)‖^2 ≤ 1-δ
    simpa using sub_nonneg.mpr hδ
  · simpa using hR

theorem eventually_uniform_prescribedTracePoissonTests
    (h : BulkPrescribedTracePoissonLimit) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n)) atTop (𝓝 0))
    (f : BoundedContinuousFunction PlanarVagueMeasure ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ PrescribedTraceDomain (W n) (L n) δ (R n),
      dist (∫ x, f x ∂traceConditionedSpectralPointProcessLaw (centeredRingLaw (W n) (L n)) p.1 p.2)
        (∫ x, f x ∂unitPlanarPoissonLaw) < ε ∧
      dist (∫ x, f x ∂traceConditionedSpectralPointProcessLaw (centeredOpenLaw (W n) (L n)) p.1 p.2)
        (∫ x, f x ∂unitPlanarPoissonLaw) < ε := by
  apply eventually_forall_mem_of_forall_sequences
    (fun n ↦ prescribedTraceDomain_nonempty hδ'.le (zero_le_one.trans (hR n)))
  intro x hx
  obtain ⟨hRing,hOpen⟩ := h δ hδ hδ' W L hW hL hN hScale R hR hGrowth (fun n ↦ (x n).1)
    (fun n ↦ (x n).2) (fun n ↦ (hx n).1) (fun n ↦ (hx n).2)
  exact (Metric.tendsto_nhds.mp (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hRing f) ε hε).and
    (Metric.tendsto_nhds.mp (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hOpen f) ε hε)

end NHBandPoisson
