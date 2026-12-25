module

public import NHBandPoisson.PlanarVaguePortmanteau
public import NHBandPoisson.PlanarPoissonWindowCounts
public import NHBandPoisson.PoissonPointProcessLimit

/-! Joint counts in compact observation windows with area-null frontiers
are continuity events for the planar Poisson limit. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

/-- On integer-valued configurations, these open bands in the window
masses specify the vector of counts exactly. -/
def planarWindowCountEvent (B : I→Set ℂ) (k : I→ℕ) : Set PlanarVagueMeasure :=
  {p | ∀ i,|p.measure.real (B i)-(k i:ℝ)|<1/2}

private theorem one_le_abs_natCast_sub_of_ne {m n : ℕ} (h : m≠n) :
    (1:ℝ)≤|(m:ℝ)-(n:ℝ)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have he : (m:ℝ)+1≤(n:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hlt)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have he : (n:ℝ)+1≤(m:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hgt)
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem mem_planarWindowCountEvent_iff {B : I→Set ℂ} {k n : I→ℕ} {p : PlanarVagueMeasure}
    (hNat : ∀ i,p.measure.real (B i)=(n i:ℝ)) :
    p∈planarWindowCountEvent B k ↔ ∀ i,n i=k i := by
  change (∀ i,|p.measure.real (B i)-(k i:ℝ)|<1/2) ↔ _
  simp_rw [hNat]
  constructor
  · intro h i
    by_contra hn
    exact (not_lt_of_ge (one_le_abs_natCast_sub_of_ne hn)) ((h i).trans (by norm_num))
  · intro h i
    rw [h i,sub_self,abs_zero]
    norm_num

theorem measurableSet_planarWindowCountEvent {B : I→Set ℂ} (hB : ∀ i,IsCompact (B i)) (k : I→ℕ) :
    MeasurableSet (planarWindowCountEvent B k) := by
  have he : planarWindowCountEvent B k =
      ⋂ i,{p : PlanarVagueMeasure | |p.measure.real (B i)-(k i:ℝ)|<1/2} := by
    ext p
    simp only [planarWindowCountEvent,Set.mem_iInter,Set.mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt
    (continuous_abs.measurable.comp ((PlanarVagueMeasure.measurable_compactWindowMass (hB i)).sub_const _))
    measurable_const

private theorem notMem_frontier_planarWindowCountEvent {B : I→Set ℂ}
    (hB : ∀ i,IsCompact (B i)) (k : I→ℕ) (p : PlanarVagueMeasure)
    (hFront : ∀ i,p.measure (frontier (B i))=0) {n : I→ℕ}
    (hNat : ∀ i,p.measure.real (B i)=(n i:ℝ)) :
    p∉frontier (planarWindowCountEvent B k) := by
  classical
  let E := planarWindowCountEvent B k
  let f (i : I) (q : PlanarVagueMeasure) := |q.measure.real (B i)-(k i:ℝ)|
  have hf (i : I) : ContinuousAt (f i) p :=
    ((PlanarVagueMeasure.continuousAt_windowMass (hB i).measurableSet (hB i).closure
      (hFront i)).sub continuousAt_const).abs
  by_cases he : ∀ i,n i=k i
  · have hEach (i : I) : f i p<1/2 := (mem_planarWindowCountEvent_iff hNat).mpr he i
    have hNear : ∀ᶠ q in 𝓝 p,∀ i,f i q<1/2 :=
      eventually_all.mpr fun i ↦ (hf i).eventually (isOpen_Iio.mem_nhds (hEach i))
    have hInterior : p∈interior E := mem_interior_iff_mem_nhds.mpr hNear
    exact fun h ↦ h.2 hInterior
  · push Not at he
    obtain ⟨i,hi⟩ := he
    have hDist : (1:ℝ)≤f i p := by
      dsimp only [f]
      rw [hNat]
      exact one_le_abs_natCast_sub_of_ne hi
    have hNear : ∀ᶠ q in 𝓝 p,1/2<f i q :=
      (hf i).eventually (isOpen_Ioi.mem_nhds ((by norm_num : (1:ℝ)/2<1).trans_le hDist))
    have hComp : Eᶜ∈𝓝 p := hNear.mono fun q hq hEq ↦ (not_lt_of_ge hq.le) (hEq i)
    have hInterior : p∈interior Eᶜ := mem_interior_iff_mem_nhds.mpr hComp
    rw [interior_compl] at hInterior
    exact fun h ↦ hInterior h.1

theorem unitPlanarPoissonLaw_frontier_windowCountEvent {B : I→Set ℂ}
    (hB : ∀ i,IsCompact (B i)) (hNull : ∀ i,volume (frontier (B i))=0) (k : I→ℕ) :
    (unitPlanarPoissonLaw:Measure PlanarVagueMeasure) (frontier (planarWindowCountEvent B k))=0 := by
  have hFront : ∀ᵐ x ∂PlanarPoissonSample.law,∀ i,
      PlanarPoissonSample.atoms x (frontier (B i))=0 :=
    ae_all_iff.mpr fun i ↦ PlanarPoissonSample.ae_atoms_null_of_volume_null
      isClosed_frontier.measurableSet (hNull i)
  have hEvent : ∀ᵐ x ∂PlanarPoissonSample.law,
      PlanarPoissonSample.configuration x∉frontier (planarWindowCountEvent B k) := by
    filter_upwards [hFront] with x hx
    have hNat (i : I) : ∃ n : ℕ,(PlanarPoissonSample.configuration x).measure.real (B i)=(n:ℝ) := by
      obtain ⟨n,hn⟩ := PlanarPoissonSample.exists_nat_atoms_apply_of_bounded x (hB i).measurableSet
        (hB i).isBounded
      refine ⟨n,?_⟩
      change (PlanarPoissonSample.atoms x (B i)).toReal=(n:ℝ)
      rw [hn,ENNReal.toReal_natCast]
    choose n hn using hNat
    exact notMem_frontier_planarWindowCountEvent hB k (PlanarPoissonSample.configuration x) hx hn
  change (PlanarPoissonSample.law.map PlanarPoissonSample.configuration)
    (frontier (planarWindowCountEvent B k))=0
  rw [Measure.map_apply PlanarPoissonSample.continuous_configuration.measurable isClosed_frontier.measurableSet]
  have h := ae_iff.mp hEvent
  simpa only [Set.preimage,not_not] using h

theorem tendsto_planarWindowCountProbabilities
    {J : Type*} {l : Filter J} {P : J→ProbabilityMeasure PlanarVagueMeasure}
    (h : Tendsto P l (𝓝 unitPlanarPoissonLaw)) {B : I→Set ℂ}
    (hB : ∀ i,IsCompact (B i)) (hNull : ∀ i,volume (frontier (B i))=0) (k : I→ℕ) :
    Tendsto (fun j ↦ (P j:Measure PlanarVagueMeasure) (planarWindowCountEvent B k)) l
      (𝓝 ((unitPlanarPoissonLaw:Measure PlanarVagueMeasure) (planarWindowCountEvent B k))) :=
  PlanarVagueMeasure.tendsto_measure_of_null_frontier_of_weak_tendsto
    unitPlanarPoissonLaw_innerRegular h (unitPlanarPoissonLaw_frontier_windowCountEvent hB hNull k)

end NHBandPoisson
