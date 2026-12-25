module

public import NHBandPoisson.FiniteViewStateCellCoupling
public import NHBandPoisson.FiniteStateVagueConvergence
public import NHBandPoisson.PoissonMultiViewMatching

/-! Coupling on a fixed bounded Borel observation window gives
almost-sure vague convergence of the restricted spectra and eventual
equality of the counts, including for windows with large frontiers. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson (State configuration MatchesWithin)
open PlanarVagueMeasure (borelWindowCountVector)

theorem ae_stateView_marks_covered_of_restriction
    {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → State) (Q : Ω → PlanarVagueMeasure)
    {U : Set ℂ} {B : J → Set ℂ} (hA : MeasurableSet (⋃ i,B i))
    (hRestrict : ∀ a,(configuration (p a)).measure=(Q a).measure.restrict U)
    (hNull : ∀ᵐ a ∂μ,(Q a).measure (U \ ⋃ i,B i)=0) :
    ∀ᵐ a ∂μ,∀ i∈Finset.range (p a).1,∃ j,(p a).2 i∈B j := by
  filter_upwards [hNull] with a ha i hi
  apply mem_iUnion.mp
  apply activeMarks_mem_of_compl_measure_zero (p a) _ i hi
  rw [hRestrict,Measure.restrict_apply hA.compl,inter_comm]
  exact ha

set_option maxHeartbeats 2000000 in
theorem exists_fullSequenceBoundedBorelStateViewsCoupling
    {Ω : ℕ → Type*} {C : Type*} [Fintype C] [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (X : ∀ n,Ω n → C → PlanarVagueMeasure) (Z : Y → C → PlanarVagueMeasure)
    {U : Set ℂ} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    (p : ∀ n,Ω n → C → State) (q : Y → C → State)
    (hp : ∀ n c,Measurable (fun a ↦ p n a c)) (hq : ∀ c,Measurable (fun y ↦ q y c))
    (hSourceRestrict : ∀ n a c,(configuration (p n a c)).measure=(X n a c).measure.restrict U)
    (hTargetRestrict : ∀ y c,(configuration (q y c)).measure=(Z y c).measure.restrict U)
    (hSourceNull : ∀ n c (D : Set ℂ),MeasurableSet D → volume D=0 →
      ∀ᵐ a ∂μ n,(X n a c).measure D=0)
    (hTargetNull : ∀ c (D : Set ℂ),MeasurableSet D → volume D=0 →
      ∀ᵐ y ∂ν,(Z y c).measure D=0)
    (hVar : ∀ m : ℕ,∀ B : Fin m → Set ℂ,(∀ i,MeasurableSet (B i)) →
      (∀ i,Bornology.IsBounded (B i)) → ∀ ε>0,∀ᶠ n in atTop,∀ S : Set (C → Fin m → ℕ),
        |((μ n).map (fun a c ↦ borelWindowCountVector B (X n a c))).real S -
          (ν.map (fun y c ↦ borelWindowCountVector B (Z y c))).real S|≤ε) :
    ∃ P : Measure ((Y × ℝ) × (∀ n,Ω n)),
      P.map (fun a ↦ a.1.1)=ν ∧
        (∀ n,P.map (fun a ↦ a.2 n)=μ n) ∧
        ∀ᵐ a ∂P,
          Tendsto (fun n c ↦ configuration (p n (a.2 n) c)) atTop
            (𝓝 (fun c ↦ configuration (q a.1.1 c))) ∧
          ∀ᶠ n in atTop,∀ c,(p n (a.2 n) c).1=(q a.1.1 c).1 := by
  obtain ⟨R,_,hR⟩ := hUb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  have hUk : U⊆ball (0:ℂ) (k:ℝ) := hR.trans (ball_subset_ball hk.le)
  let r (j : ℕ) := (1/2:ℝ)^j
  choose m hm hMesh using fun j ↦ exists_diskGridResolution k (show 0<r j by unfold r; positivity)
  let C₀ (j : ℕ) := diskGridCell k (m j)
  let B (j : ℕ) (i : Fin (m j*m j)) := U∩C₀ j i
  let D (j : ℕ) := U \ ⋃ i,B j i
  have hB (j : ℕ) (i : Fin (m j*m j)) : MeasurableSet (B j i) :=
    hU.inter (measurableSet_diskGridCell _ _ _)
  have hA (j : ℕ) : MeasurableSet (⋃ i,B j i) := MeasurableSet.iUnion (hB j)
  have hSub j i : B j i⊆U := inter_subset_left
  have hBb j i : Bornology.IsBounded (B j i) := hUb.subset (hSub j i)
  have hNull (j : ℕ) : volume (D j)=0 := by
    have hCover := (ae_eq_set.mp (iUnion_diskGridCell_ae_eq_ball k (hm j))).2
    apply measure_mono_null _ hCover
    intro w hw
    refine ⟨hUk hw.1,?_⟩
    rintro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hw.2 (mem_iUnion.mpr ⟨i,hw.1,hi⟩)
  have hDis (j : ℕ) : Pairwise fun i l ↦ Disjoint (B j i) (B j l) := by
    intro i l hil
    exact (pairwise_disjoint_diskGridCell k (m j) hil).mono inter_subset_right inter_subset_right
  have hDiam j i x y (hx : x∈B j i) (hy : y∈B j i) : ‖x-y‖≤r j :=
    (norm_sub_le_of_mem_diskGridCell hx.2 hy.2).trans (hMesh j)
  have hSource j n c := ae_stateView_marks_covered_of_restriction (μ n)
    (fun a ↦ p n a c) (fun a ↦ X n a c) (hA j) (fun a ↦ hSourceRestrict n a c)
    (hSourceNull n c (D j) (hU.diff (hA j)) (hNull j))
  have hTarget j c := ae_stateView_marks_covered_of_restriction ν
    (fun y ↦ q y c) (fun y ↦ Z y c) (hA j) (fun y ↦ hTargetRestrict y c)
    (hTargetNull c (D j) (hU.diff (hA j)) (hNull j))
  obtain ⟨d,hd,P,hP,hMarg,hMatch⟩ := exists_fullSequenceStateViewsMatching_of_cellCounts μ ν
    (fun _ ↦ p) (fun _ ↦ q) (fun _ ↦ hp) (fun _ ↦ hq) B hB hBb hDis r hDiam hSource hTarget
    (fun j ε hε ↦ by
      have hs (n : ℕ) : (fun a c ↦ borelWindowCountVector (B j) (configuration (p n a c))) =
          fun a c ↦ borelWindowCountVector (B j) (X n a c) := by
        funext a c i
        change ⌊(configuration (p n a c)).measure.real (B j i)⌋₊=_
        rw [Measure.real,hSourceRestrict,Measure.restrict_apply (hB j i),inter_eq_left.mpr (hSub j i)]
        rfl
      have ht : (fun y c ↦ borelWindowCountVector (B j) (configuration (q y c))) =
          fun y c ↦ borelWindowCountVector (B j) (Z y c) := by
        funext y c i
        change ⌊(configuration (q y c)).measure.real (B j i)⌋₊=_
        rw [Measure.real,hTargetRestrict,Measure.restrict_apply (hB j i),inter_eq_left.mpr (hSub j i)]
        rfl
      simp_rw [hs,ht]
      exact hVar _ (B j) (hB j) (hBb j) ε hε)
  refine ⟨P,hP,hMarg,?_⟩
  have hr : Tendsto (fun n ↦ r (d n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ)<1)).comp hd
  filter_upwards [hMatch] with a ha
  refine ⟨tendsto_pi_nhds.mpr ?_,ha.mono fun n hn c ↦ (hn c).count_eq⟩
  intro c
  exact FinitePlanarPoisson.tendsto_configuration_of_matchesWithin hr (ha.mono fun n hn ↦ hn c)

end NHBandPoisson
