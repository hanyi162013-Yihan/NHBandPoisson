module

public import NHBandPoisson.PeriodicWindowBoundaryPoissonRate
public import NHBandPoisson.PoissonBorelWindowDirectLimit
public import NHBandPoisson.RotatedRectangleFrontierArea
public import NHBandPoisson.SingleCutWindowBoundaryCountRate
public import NHBandPoisson.OpenPoissonQuarterRootRate

/-! Quantitative Poisson counts in overlapping Borel windows. Each
membership region has its frontier near the original frontiers. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology BigOperators

namespace NHBandPoisson

open PlanarPoissonSample

theorem thickening_frontier_membershipRegion_subset {I : Type*} [Fintype I]
    (B : I→Set ℂ) (J : Finset I) {r : ℝ} (hr : 0<r) :
    thickening r (frontier (windowMembershipRegion B J))⊆⋃ i,thickening r (frontier (B i)) := by
  apply thickening_frontier_subset_of_ball_constant
  intro w hw v hv
  have he (i : I) : v∈B i ↔ w∈B i :=
    mem_window_iff_in_ball_outside_frontier_thickening hr
      (fun h ↦ hw (mem_iUnion.mpr ⟨i,h⟩)) v hv
  constructor
  · intro h i
    exact (he i).symm.trans (h i)
  · intro h i
    exact (he i).trans (h i)

theorem volumeReal_thickening_frontier_membershipRegion_le_sum {I : Type*} [Fintype I]
    {B : I→Set ℂ} {R r : ℝ} (hBR : ∀ i,B i⊆closedBall (0:ℂ) R)
    (J : Finset I) (hr : 0<r) (hr₁ : r≤1) :
    volume.real (thickening r (frontier (windowMembershipRegion B J)))≤
      ∑ i,volume.real (thickening r (frontier (B i))) := by
  have hU : (⋃ i,thickening r (frontier (B i)))⊆closedBall (0:ℂ) (R+1) :=
    iUnion_subset fun i ↦ frontier_thickening_subset_closedBall_add_one (hBR i) hr₁
  have hFin : (volume : Measure ℂ) (⋃ i,thickening r (frontier (B i)))≠⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) (R+1)).measure_lt_top.ne (measure_mono hU)
  exact (measureReal_mono (thickening_frontier_membershipRegion_subset B J hr) hFin).trans
    (measureReal_iUnion_fintype_le _)

def BulkBorelWindowBoundaryPoissonRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L))
    (I : Type*) [Fintype I] : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R → ∃ C>0,
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ (B : I→Set ℂ),
        (∀ i,MeasurableSet (B i)) → (∀ i,B i⊆closedBall (0:ℂ) R) →
        ∀ S : Set (I→ℕ),
        let N := W n*L n
        let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
        |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z B).real S-
          (borelWindowCountVectorLaw B).real S|≤
          C*((∑ i,volume.real (thickening (N:ℝ)⁻¹ (frontier (B i))))+
            poissonBandwidthRatio (W n) N^(1/4:ℝ))

set_option maxHeartbeats 1450000 in
theorem bulkBorelWindowBoundaryPoissonRate_of_membership_regions
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} {I : Type*} [Fintype I]
    (hDisjoint : BulkDisjointWindowBoundaryPoissonRate μ (WindowMembershipPatterns I)) :
    BulkBorelWindowBoundaryPoissonRate μ I := by
  intro δ R hδ hδ' hR
  obtain ⟨C,hC,hDisjoint⟩ := hDisjoint δ R hδ hδ' hR
  let m : ℝ := Fintype.card (WindowMembershipPatterns I)
  have hm : 0≤m := Nat.cast_nonneg _
  refine ⟨C*(1+m),mul_pos hC (by positivity),?_⟩
  intro W L hW hL hN hScale
  filter_upwards [hDisjoint W L hW hL hN hScale,hN.eventually_ge_atTop 1] with n hn hN₁ z hz B hB hBR S N s
  let Cb (J : WindowMembershipPatterns I) := windowMembershipRegion B J.val
  let T := windowCountsOfMembershipCounts (I:=I)
  let r := (N:ℝ)⁻¹
  let β := poissonBandwidthRatio (W n) N^(1/4:ℝ)
  let F := ∑ i,volume.real (thickening r (frontier (B i)))
  have hNr : (1:ℝ)≤N := by exact_mod_cast hN₁
  have hr : 0<r := inv_pos.mpr (zero_lt_one.trans_le hNr)
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ hNr
  have hβ : 0≤β := Real.rpow_nonneg (poissonBandwidthRatio_nonneg _ hN₁) _
  have hF : 0≤F := Finset.sum_nonneg (fun _ _ ↦ measureReal_nonneg)
  have hCb (J : WindowMembershipPatterns I) : MeasurableSet (Cb J) :=
    measurableSet_windowMembershipRegion hB _
  have hCR (J : WindowMembershipPatterns I) : Cb J⊆closedBall (0:ℂ) R := by
    obtain ⟨i,hi⟩ := J.property
    exact fun w hw ↦ hBR i ((hw i).mpr hi)
  have hT : Measurable T := Measurable.of_discrete
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have he := hn z hz Cb hCb hCR (pairwise_disjoint_windowMembershipRegion B) (T ⁻¹' S)
  rw [borelWindowCountVectorLaw_eq_membershipProduct hB
    (fun i ↦ (isCompact_closedBall (0:ℂ) R).isBounded.subset (hBR i)),
    scaledBandWindowCountVectorLaw_eq_membership_map _ _ _ hB]
  change |((scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z Cb).map T).real S-
    ((planarPoissonWindowCountVectorLaw Cb).map T).real S|≤C*(1+m)*(F+β)
  rw [measureReal_def,measureReal_def,Measure.map_apply hT hS,Measure.map_apply hT hS]
  refine he.trans ?_
  have hSum : (∑ J,volume.real (thickening r (frontier (Cb J))))≤m*F := by
    calc
      _≤∑ _J : WindowMembershipPatterns I,F := Finset.sum_le_sum fun J _ ↦
        volumeReal_thickening_frontier_membershipRegion_le_sum hBR J.val hr hr₁
      _=_ := by unfold m; rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change C*((∑ J,volume.real (thickening r (frontier (Cb J))))+β)≤C*(1+m)*(F+β)
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact (add_le_add hSum le_rfl).trans (by nlinarith only [hF,mul_nonneg hm hβ])

set_option maxHeartbeats 1300000 in
theorem openBorelWindowBoundaryPoissonRate_of_periodic_and_cut {I : Type*} [Fintype I]
    (hRing : BulkBorelWindowBoundaryPoissonRate matrixLaw I)
    (hCut : BulkCutPairBorelWindowBoundaryRate I bulkMeanDensityLimit) :
    BulkBorelWindowBoundaryPoissonRate openMatrixLaw I := by
  intro δ R hδ hδ' hR
  obtain ⟨C,hC,hRing⟩ := hRing δ R hδ hδ' hR
  obtain ⟨A,hA,D,hD,hCut⟩ := hCut δ hδ hδ'
  let V := (Fintype.card I:ℝ)*volume.real (closedBall (0:ℂ) R)
  let H := C+A+D*V
  have hV : 0≤V := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hH : 0<H := by unfold H; positivity
  refine ⟨H,hH,?_⟩
  intro W L hW hL hN hScale
  filter_upwards [hRing W L hW hL hN hScale,
    hCut W L hW hL hN (singleCutBandwidthScale_of_poisson hN hScale) R hR,
    eventually_singleCutBandwidthRatio_le_poissonQuarterRoot W L hN hScale,hN.eventually_ge_atTop 1] with
    n hnRing hnCut hnRate hN₁ z hz B hB hBR S N s
  let r := (N:ℝ)⁻¹
  let β := poissonBandwidthRatio (W n) N^(1/4:ℝ)
  let F := ∑ i,volume.real (thickening r (frontier (B i)))
  let P := (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s z B).real S
  let Q := (scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s z B).real S
  let T := (borelWindowCountVectorLaw B).real S
  have hβ : 0≤β := Real.rpow_nonneg (poissonBandwidthRatio_nonneg _ hN₁) _
  have hF : 0≤F := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hVol : 0≤∑ i,volume.real (B i) := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hVs : (∑ i,volume.real (B i))≤V := by
    calc
      _≤∑ _i : I,volume.real (closedBall (0:ℂ) R) := Finset.sum_le_sum fun i _ ↦
        measureReal_mono (hBR i) (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne
      _=_ := by unfold V; rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hP : |P-T|≤C*(F+β) := hnRing z hz B hB hBR S
  have hQ : |Q-P|≤A*F+(D*V)*β := by
    rw [abs_sub_comm Q P]
    exact (hnCut z hz B hB hBR S).trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left hnRate (mul_nonneg hD.le hVol)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVs hD.le) hβ)))
  change |Q-T|≤H*(F+β)
  refine (abs_sub_le Q P T).trans ((add_le_add hQ hP).trans ?_)
  unfold H
  nlinarith only [mul_nonneg hA hβ,mul_nonneg (mul_nonneg hD.le hV) hF]

end NHBandPoisson
