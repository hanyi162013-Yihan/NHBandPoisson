module

public import NHBandPoisson.FiniteObservationWindowContinuity
public import NHBandPoisson.DiscreteProbabilityVariation
public import NHBandPoisson.IndependentEmpiricalWeakLimit

/-! Weak convergence of finite counting measures gives total variation
convergence of any finite vector of continuity-set counts. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Topology ENNReal

namespace NHBandPoisson.FiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [HasOuterApproxClosed X] [Nonempty X]
variable {I : Type*} [Fintype I]

private theorem one_le_abs_natCast_sub_of_ne {a b : ℕ} (h : a≠b) : 1≤|(a:ℝ)-b| := by
  rcases lt_or_gt_of_ne h with hab | hab
  · have hc : (a:ℝ)+1≤(b:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hab
    rw [abs_sub_comm,abs_of_nonneg (by linarith)]
    linarith
  · have hc : (b:ℝ)+1≤(a:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hab
    rw [abs_of_nonneg (by linarith)]
    linarith

def countRegion (D : I→Set X) (k : I→ℕ) : Set (FiniteBorelObservation X) :=
  {p | ∀ i,|(p.finiteMeasure:Measure X).real (D i)-(k i:ℝ)|<1/2}

omit [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X] [Nonempty X] [Fintype I] in
theorem mem_countRegion_iff {D : I→Set X} {k j : I→ℕ} {q : FiniteBorelObservation X}
    (hRead : ∀ i,(q.finiteMeasure:Measure X).real (D i)=(j i:ℝ)) :
    q∈countRegion D k ↔ j=k := by
  constructor
  · intro h
    funext i
    have hx := h i
    rw [hRead i] at hx
    exact by_contradiction fun hne ↦ (not_le_of_gt (hx.trans (by norm_num))) (one_le_abs_natCast_sub_of_ne hne)
  · rintro rfl i
    rw [hRead i,sub_self,abs_zero]
    norm_num

theorem notMem_frontier_countRegion {D : I→Set X} {k j : I→ℕ} {q : FiniteBorelObservation X}
    (hRead : ∀ i,(q.finiteMeasure:Measure X).real (D i)=(j i:ℝ))
    (hNull : ∀ i,(q.finiteMeasure:Measure X) (frontier (D i))=0) :
    q∉frontier (countRegion D k) := by
  have hC (i : I) : ContinuousAt (fun p : FiniteBorelObservation X ↦
      |(p.finiteMeasure:Measure X).real (D i)-(k i:ℝ)|) q :=
    ((continuousAt_windowMass (hNull i)).sub_const (k i:ℝ)).abs
  by_cases h : j=k
  · subst j
    have hI : q∈interior (countRegion D k) := by
      apply mem_interior_iff_mem_nhds.mpr
      apply eventually_all.mpr
      intro i
      exact (hC i).eventually (Iio_mem_nhds ((mem_countRegion_iff hRead).mpr rfl i))
    exact fun hF ↦ hF.2 hI
  · have h' : ∃ i,j i≠k i := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨i,hi⟩ := h'
    have hNear := (hC i).eventually (Ioi_mem_nhds
      (show (1/2:ℝ) < |(q.finiteMeasure:Measure X).real (D i)-(k i:ℝ)| from by
        rw [hRead i]
        exact (by norm_num : (1/2:ℝ)<1).trans_le (one_le_abs_natCast_sub_of_ne hi)))
    have hI : q∈interior (countRegion D k)ᶜ := mem_interior_iff_mem_nhds.mpr
      (hNear.mono fun p hp hP ↦ (not_lt_of_gt hp) (hP i))
    rw [interior_compl] at hI
    exact fun hF ↦ hI hF.1

set_option maxHeartbeats 2500000 in
theorem tendstoUniformly_countLaw_of_weak
    {Ω : Type*} [MeasurableSpace Ω] {Ωₙ : ℕ→Type*} [∀ n,MeasurableSpace (Ωₙ n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (μₙ : ∀ n,Measure (Ωₙ n)) [∀ n,IsProbabilityMeasure (μₙ n)]
    {Y : Ω→FiniteBorelObservation X} {Yₙ : ∀ n,Ωₙ n→FiniteBorelObservation X}
    (hY : Measurable Y) (hYₙ : ∀ n,Measurable (Yₙ n))
    (hQ : (observationLaw μ hY : Measure (FiniteBorelObservation X)).InnerRegularWRT IsCompact IsOpen)
    (hL : Tendsto (fun n ↦ observationLaw (μₙ n) (hYₙ n)) atTop (𝓝 (observationLaw μ hY)))
    (D : I→Set X) {C : Ω→I→ℕ} {Cₙ : ∀ n,Ωₙ n→I→ℕ}
    (hC : Measurable C) (hCₙ : ∀ n,Measurable (Cₙ n))
    (hRead : ∀ x i,((Y x).finiteMeasure:Measure X).real (D i)=(C x i:ℝ))
    (hReadₙ : ∀ n x i,((Yₙ n x).finiteMeasure:Measure X).real (D i)=(Cₙ n x i:ℝ))
    (hNull : ∀ᵐ x ∂μ,∀ i,((Y x).finiteMeasure:Measure X) (frontier (D i))=0) :
    TendstoUniformly (fun n S ↦ ((μₙ n).map (Cₙ n)).real S) (fun S ↦ (μ.map C).real S) atTop := by
  let P n := observationLaw (μₙ n) (hYₙ n)
  let Q := observationLaw μ hY
  let M n := (μₙ n).map (Cₙ n)
  let N := μ.map C
  let : ∀ n,IsProbabilityMeasure (M n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (hCₙ n).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure N :=
    (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).mpr inferInstance
  apply tendstoUniformly_discreteProbability_of_singletons M N
  intro k
  let E := countRegion D k
  have hA : ∀ᵐ x ∂μ,Y x∉frontier E :=
    hNull.mono fun x hx ↦ notMem_frontier_countRegion (hRead x) hx
  have h0 : (Q:Measure (FiniteBorelObservation X)) (frontier E)=0 := by
    change (μ.map Y) (frontier E)=0
    rw [Measure.map_apply hY isClosed_frontier.measurableSet]
    simpa only [not_not,preimage,ofPred_mem_eq] using (ae_iff.mp hA)
  have hEq : ∀ᵐ x ∂μ,(Y x∈interior E ↔ C x=k) ∧ (Y x∈closure E ↔ C x=k) := by
    filter_upwards [hA] with x hx
    have hEq := mem_countRegion_iff (D:=D) (k:=k) (hRead x)
    have hc : Y x∈closure E → Y x∈interior E := fun h ↦ by by_contra! hi; exact hx ⟨h,hi⟩
    exact ⟨⟨fun h ↦ hEq.mp (interior_subset h),fun h ↦ hc (subset_closure (hEq.mpr h))⟩,
      ⟨fun h ↦ hEq.mp (interior_subset (hc h)),fun h ↦ subset_closure (hEq.mpr h)⟩⟩
  have hLoEq : (Q:Measure (FiniteBorelObservation X)) (interior E)=N {k} := by
    change (μ.map Y) (interior E)=(μ.map C) {k}
    rw [Measure.map_apply hY isOpen_interior.measurableSet,Measure.map_apply hC (measurableSet_singleton k)]
    exact measure_congr (hEq.mono fun x hx ↦ propext hx.1)
  have hHiEq : (Q:Measure (FiniteBorelObservation X)) (closure E)=N {k} := by
    change (μ.map Y) (closure E)=(μ.map C) {k}
    rw [Measure.map_apply hY isClosed_closure.measurableSet,Measure.map_apply hC (measurableSet_singleton k)]
    exact measure_congr (hEq.mono fun x hx ↦ propext hx.2)
  have hLo := tendsto_probability_of_null_frontier hQ hL
    (measure_mono_null (frontier_interior_subset (s:=E)) h0)
  have hHi := tendsto_probability_of_null_frontier hQ hL
    (measure_mono_null (frontier_closure_subset (s:=E)) h0)
  change Tendsto (fun n ↦ (P n:Measure (FiniteBorelObservation X)) (interior E)) atTop
    (𝓝 ((Q:Measure (FiniteBorelObservation X)) (interior E))) at hLo
  change Tendsto (fun n ↦ (P n:Measure (FiniteBorelObservation X)) (closure E)) atTop
    (𝓝 ((Q:Measure (FiniteBorelObservation X)) (closure E))) at hHi
  rw [hLoEq] at hLo
  rw [hHiEq] at hHi
  apply (ENNReal.continuousAt_toReal (measure_ne_top N _)).tendsto.comp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hHi (fun n ↦ ?_) (fun n ↦ ?_)
  · change ((μₙ n).map (Yₙ n)) (interior E)≤((μₙ n).map (Cₙ n)) {k}
    rw [Measure.map_apply (hYₙ n) isOpen_interior.measurableSet,
      Measure.map_apply (hCₙ n) (measurableSet_singleton k)]
    exact measure_mono (fun x hx ↦ (mem_countRegion_iff (hReadₙ n x)).mp (interior_subset hx))
  · change ((μₙ n).map (Cₙ n)) {k}≤((μₙ n).map (Yₙ n)) (closure E)
    rw [Measure.map_apply (hYₙ n) isClosed_closure.measurableSet,
      Measure.map_apply (hCₙ n) (measurableSet_singleton k)]
    exact measure_mono (fun x hx ↦ subset_closure ((mem_countRegion_iff (hReadₙ n x)).mpr hx))

end NHBandPoisson.FiniteBorelObservation
