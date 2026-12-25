module

public import NHBandPoisson.FiniteProperSwitchTimes

/-! Infinite tie sets in a finite configuration arise from coincident
distance profiles that share a nearest interval. A rational witness
makes finiteness measurable. -/

@[expose] public section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

def CoincidentNearestProfilesAt {I : Type*} (x : I → ℂ) (r t : ℝ) : Prop :=
  t ∈ Ioo 0 r ∧ ∃ i j : I, i ≠ j ∧ (x j).re = (x i).re ∧
    dist (x i) (t : ℂ) = dist (x j) (t : ℂ) ∧ ∀ k : I,
      ((x k).re = (x i).re ∧ dist (x i) (t : ℂ) = dist (x k) (t : ℂ)) ∨
        dist (x i) (t : ℂ) < dist (x k) (t : ℂ)

theorem coincidentNearestProfilesAt_eventually {I : Type*} [Finite I] {x : I → ℂ} {r t : ℝ}
    (h : CoincidentNearestProfilesAt x r t) : ∀ᶠ u in 𝓝 t, CoincidentNearestProfilesAt x r u := by
  obtain ⟨ht,i,j,hij,hRe,hEq,hMin⟩ := h
  let D (k : I) (s : ℝ) := dist (x k) (s : ℂ)
  have hD (k : I) : Continuous (D k) := continuous_const.dist Complex.continuous_ofReal
  have hNear (k : I) : ∀ᶠ u in 𝓝 t, ((x k).re = (x i).re ∧ D i u = D k u) ∨ D i u < D k u := by
    rcases hMin k with ⟨he,hD⟩ | hlt
    · exact Eventually.of_forall fun u ↦ Or.inl ⟨he,dist_eq_at_real_of_re_eq_of_dist_eq he hD u⟩
    · exact (((hD i).continuousAt.eventually_lt (hD k).continuousAt hlt).mono fun _ h ↦ Or.inr h)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2,eventually_all.mpr hNear] with u hu hU
  exact ⟨hu,i,j,hij,hRe,dist_eq_at_real_of_re_eq_of_dist_eq hRe hEq u,hU⟩

theorem coincidentNearestProfilesAt_mem_nearestTieTimes {I : Type*} {x : I → ℂ} {r t : ℝ}
    (h : CoincidentNearestProfilesAt x r t) : t ∈ nearestTieTimes x ∩ Ioo 0 r := by
  obtain ⟨ht,i,j,hij,_,hEq,hAll⟩ := h
  exact ⟨⟨i,j,hij,fun k ↦ (hAll k).elim (fun h ↦ h.2.le) le_of_lt,hEq⟩,ht⟩

private theorem coincidentNearestProfilesAt_of_mem_notMem_proper {I : Type*} [LinearOrder I]
    {x : I → ℂ} {r t : ℝ} (hT : t ∈ nearestTieTimes x ∩ Ioo 0 r)
    (hOut : t ∉ segmentPairTime x '' segmentProperTiePairs x r) :
    CoincidentNearestProfilesAt x r t := by
  obtain ⟨⟨i,j,hij,hMin,hEq⟩,ht⟩ := hT
  have hGive (a b : I) (hab : a < b) (hRe : (x b).re ≠ (x a).re)
      (he : dist (x a) (t : ℂ) = dist (x b) (t : ℂ))
      (hM : ∀ q, dist (x a) (t : ℂ) ≤ dist (x q) (t : ℂ)) : False := by
    apply hOut
    have hF : segmentPairTime x (a,b) = t := realBisectorTime_eq_of_dist_eq hRe he
    refine ⟨(a,b),⟨hab,hRe,?_⟩,hF⟩
    rw [hF]
    exact ⟨ht,hM⟩
  have hRe (k : I) (he : dist (x i) (t : ℂ) = dist (x k) (t : ℂ)) : (x k).re = (x i).re := by
    rcases lt_trichotomy i k with h | rfl | h
    · exact not_not.mp (fun hNe ↦ hGive i k h hNe he hMin)
    · rfl
    · exact not_not.mp (fun hNe ↦ hGive k i h (Ne.symm hNe) he.symm fun q ↦ he ▸ hMin q)
  exact ⟨ht,i,j,hij,hRe j hEq,hEq,fun k ↦
    ((hMin k).eq_or_lt).elim (fun he ↦ Or.inl ⟨hRe k he,he⟩) Or.inr⟩

theorem infinite_nearestTieTimes_inter_Ioo_iff_exists_rat {I : Type*} [Finite I] [LinearOrder I]
    (x : I → ℂ) (r : ℝ) :
    (nearestTieTimes x ∩ Ioo 0 r).Infinite ↔ ∃ q : ℚ, CoincidentNearestProfilesAt x r q := by
  constructor
  · intro hInf
    have hFin : (segmentPairTime x '' segmentProperTiePairs x r).Finite :=
      (Set.toFinite (segmentProperTiePairs x r)).image _
    obtain ⟨t,ht,hOut⟩ := not_subset.mp (fun h ↦ hInf (hFin.subset h))
    have hN := coincidentNearestProfilesAt_eventually (coincidentNearestProfilesAt_of_mem_notMem_proper ht hOut)
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hN
    obtain ⟨q,hLo,hHi⟩ := exists_rat_btwn (show t-ε < t+ε by linarith)
    refine ⟨q,hBall ?_⟩
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  · rintro ⟨q,hq⟩
    have hh : nearestTieTimes x ∩ Ioo 0 r ∈ 𝓝 (q:ℝ) :=
      (coincidentNearestProfilesAt_eventually hq).mono fun _ h ↦ coincidentNearestProfilesAt_mem_nearestTieTimes h
    exact infinite_of_mem_nhds _ hh

theorem measurableSet_coincidentNearestProfilesAt {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {X : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i)) (r t : ℝ) :
    MeasurableSet {p | CoincidentNearestProfilesAt (X p) r t} := by
  let R (i : I) (p : Ω) := (X p i).re
  let D (i : I) (p : Ω) := dist (X p i) (t : ℂ)
  have hR (i : I) : Measurable (R i) := Complex.continuous_re.measurable.comp (hX i)
  have hD (i : I) : Measurable (D i) := (hX i).dist measurable_const
  let A (i j : I) : Set Ω := {p | i ≠ j} ∩ {p | R j p = R i p} ∩ {p | D i p = D j p}
  let B (i k : I) : Set Ω := ({p | R k p = R i p} ∩ {p | D i p = D k p}) ∪ {p | D i p < D k p}
  have hA (i j : I) : MeasurableSet (A i j) := by
    have hNe : MeasurableSet ({p : Ω | i ≠ j}) := by by_cases h : i = j <;> simp [h]
    exact (hNe.inter (measurableSet_eq_fun (hR j) (hR i))).inter (measurableSet_eq_fun (hD i) (hD j))
  have hB (i k : I) : MeasurableSet (B i k) :=
    ((measurableSet_eq_fun (hR k) (hR i)).inter (measurableSet_eq_fun (hD i) (hD k))).union
      (measurableSet_lt (hD i) (hD k))
  have he : {p | CoincidentNearestProfilesAt (X p) r t} =
      {p | t ∈ Ioo 0 r} ∩ ⋃ i : I, ⋃ j : I, A i j ∩ ⋂ k : I, B i k := by
    ext p
    simp only [CoincidentNearestProfilesAt,mem_ofPred_eq,mem_inter_iff,mem_iUnion,mem_iInter,mem_union,A,B,R,D]
    exact and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ by tauto
  rw [he]
  have hI : MeasurableSet ({p : Ω | t ∈ Ioo 0 r}) := by by_cases h : t ∈ Ioo 0 r <;> simp [h]
  exact hI.inter (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
    (hA i j).inter (MeasurableSet.iInter (hB i)))

theorem measurableSet_finite_nearestTieTimes_inter_Ioo {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
    [LinearOrder I] {X : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i)) (r : ℝ) :
    MeasurableSet {p | (nearestTieTimes (X p) ∩ Ioo 0 r).Finite} := by
  have he : {p | (nearestTieTimes (X p) ∩ Ioo 0 r).Finite} =
      (⋃ q : ℚ, {p | CoincidentNearestProfilesAt (X p) r q})ᶜ := by
    ext p
    simp only [mem_ofPred_eq,mem_compl_iff,mem_iUnion,← infinite_nearestTieTimes_inter_Ioo_iff_exists_rat,
      not_infinite]
  rw [he]
  exact (MeasurableSet.iUnion fun q : ℚ ↦ measurableSet_coincidentNearestProfilesAt hX r q).compl

end NHBandPoisson
