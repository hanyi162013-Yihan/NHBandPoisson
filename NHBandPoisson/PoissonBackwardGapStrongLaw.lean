module

public import NHBandPoisson.PoissonBackwardGapClippedAverages
public import NHBandPoisson.PoissonObservationCellLength
public import NHBandPoisson.PoissonSwitchStrongLaw

/-! Empirical predecessor-gap counts per unit length converge
almost surely to the stationary gap intensity. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_poissonBackwardGapIntensity_real_bounded (K : Set ℝ≥0∞) :
    Tendsto (fun R : ℕ ↦ poissonBackwardGapIntensity.real (K ∩ Iio (ENNReal.ofReal (R:ℝ))))
      atTop (𝓝 (poissonBackwardGapIntensity.real K)) := by
  let B (R : ℕ) := K ∩ Iio (ENNReal.ofReal (R:ℝ))
  have hMono : Monotone B := fun _ _ h ↦ inter_subset_inter_right _
    (Iio_subset_Iio (ENNReal.ofReal_le_ofReal (by exact_mod_cast h)))
  have hUnion : (⋃ R, B R) = K ∩ Iio (∞:ℝ≥0∞) := by
    ext g
    simp only [B,mem_iUnion,mem_inter_iff,mem_Iio]
    constructor
    · rintro ⟨R,hK,hR⟩
      exact ⟨hK,hR.trans ENNReal.ofReal_lt_top⟩
    · rintro ⟨hK,hFin⟩
      obtain ⟨R,hR⟩ := exists_nat_gt g.toReal
      refine ⟨R,hK,?_⟩
      have hPos : 0 < (R:ℝ) := ENNReal.toReal_nonneg.trans_lt hR
      simpa only [ENNReal.ofReal_toReal hFin.ne] using (ENNReal.ofReal_lt_ofReal_iff hPos).mpr hR
  have hEq : poissonBackwardGapIntensity (⋃ R, B R) = poissonBackwardGapIntensity K := by
    rw [hUnion]
    apply measure_congr
    filter_upwards [ae_poissonBackwardGapIntensity_pos_lt_top] with g hg
    exact propext (and_iff_left hg.2)
  have h := tendsto_measure_iUnion_atTop (μ := poissonBackwardGapIntensity) hMono
  rw [hEq] at h
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h

private theorem clippedBackwardGapPartialSum_le {K B : Set ℝ≥0∞} (hB : MeasurableSet B)
    (hSub : B ⊆ K) (m n : ℕ) (p : State) :
    partialObservationSum (fun j ↦ clippedUnitBackwardGapCount m (j:ℝ) B) n p ≤
      (backwardGapMarkCount (Ioo 0 (n:ℝ)) K p).toReal := by
  let Q := lineBackwardGapMeasure (poissonLineSwitchObservation p)
  let E (j : ℕ) := Ioo (j:ℝ) ((j:ℝ)+1) ×ˢ B
  have hD : Pairwise (Disjoint on E) := by
    intro i j hij
    apply disjoint_left.mpr
    intro q hi hj
    have hi' : (i:ℝ) < q.1 ∧ q.1 < (i:ℝ)+1 := hi.1
    have hj' : (j:ℝ) < q.1 ∧ q.1 < (j:ℝ)+1 := hj.1
    rcases lt_or_gt_of_ne hij with h | h
    · have hl : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
    · have hl : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
  have hUnion : (⋃ j ∈ Finset.range n, E j) ⊆ Ioo (0:ℝ) (n:ℝ) ×ˢ K := by
    intro q hq
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    obtain ⟨hj,hq⟩ := mem_iUnion.mp hj
    have hT : q.1 ∈ Ioo (j:ℝ) ((j:ℝ)+1) := hq.1
    have hN : (j:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
    exact ⟨⟨(Nat.cast_nonneg j).trans_lt hT.1,hT.2.trans_le hN⟩,hSub hq.2⟩
  have hMeasure : ∑ j ∈ Finset.range n, Q (E j) ≤ backwardGapMarkCount (Ioo 0 (n:ℝ)) K p := by
    rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hD hij) (fun _ _ ↦ measurableSet_Ioo.prod hB)]
    exact measure_mono hUnion
  have hEach (j : ℕ) : Q (E j) ≠ ∞ :=
    (backwardGapMarkCount_Ioo_lt_top (j:ℝ) ((j:ℝ)+1) B p).ne
  calc
    _ ≤ ∑ j ∈ Finset.range n, (Q (E j)).toReal :=
      Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    _ = (∑ j ∈ Finset.range n, Q (E j)).toReal :=
      (ENNReal.toReal_sum (fun j _ ↦ hEach j)).symm
    _ ≤ _ := ENNReal.toReal_mono (backwardGapMarkCount_Ioo_lt_top 0 n K p).ne hMeasure

private theorem ae_eventually_lower_backwardGapMarkRate {K : Set ℝ≥0∞} (hK : MeasurableSet K) :
    ∀ᵐ p ∂law, ∀ x : ℝ, x < poissonBackwardGapIntensity.real K → ∀ᶠ n : ℕ in atTop,
      x < (backwardGapMarkCount (Ioo 0 (n:ℝ)) K p).toReal/(n:ℝ) := by
  have hClipped : ∀ᵐ p ∂law, ∀ R m : ℕ, Tendsto (fun n ↦ partialObservationSum
      (fun j ↦ clippedUnitBackwardGapCount m (j:ℝ) (K ∩ Iio (ENNReal.ofReal (R:ℝ)))) n p/(n:ℝ)) atTop
      (𝓝 (∫ q, clippedUnitBackwardGapCount m 0 (K ∩ Iio (ENNReal.ofReal (R:ℝ))) q ∂law)) :=
    ae_all_iff.mpr fun R ↦ ae_all_iff.mpr fun m ↦
      ae_tendsto_clippedUnitBackwardGapAverage (Nat.cast_nonneg R) m hK
  filter_upwards [hClipped] with p hp
  intro x hx
  have hR := (tendsto_order.mp (tendsto_poissonBackwardGapIntensity_real_bounded K)).1 x hx
  obtain ⟨R,hR⟩ := hR.exists
  let B := K ∩ Iio (ENNReal.ofReal (R:ℝ))
  have hB : MeasurableSet B := hK.inter measurableSet_Iio
  have hM := (tendsto_order.mp (tendsto_integral_clippedUnitBackwardGapCount hB)).1 x hR
  obtain ⟨m,hm⟩ := hM.exists
  filter_upwards [(tendsto_order.mp (hp R m)).1 x hm] with n hn
  exact hn.trans_le (div_le_div_of_nonneg_right
    (clippedBackwardGapPartialSum_le hB inter_subset_left m n p) (Nat.cast_nonneg n))

theorem backwardGapMarkCount_add_compl {T : Set ℝ} (hT : MeasurableSet T)
    {K : Set ℝ≥0∞} (hK : MeasurableSet K) (p : State) :
    backwardGapMarkCount T K p + backwardGapMarkCount T Kᶜ p = poissonLineSwitchCount T p := by
  have hD : Disjoint (T ×ˢ K) (T ×ˢ Kᶜ) := disjoint_left.mpr fun _ h h' ↦ h'.2 h.2
  unfold backwardGapMarkCount
  rw [← measure_union hD (hT.prod hK.compl),← Set.prod_union,union_compl_self,
    Set.prod_eq,preimage_univ,inter_univ,← Measure.map_apply measurable_fst hT,
    map_fst_lineBackwardGapMeasure]
  rfl

theorem ae_tendsto_backwardGapMarkRate_nat {K : Set ℝ≥0∞} (hK : MeasurableSet K) :
    ∀ᵐ p ∂law, Tendsto (fun n : ℕ ↦ (backwardGapMarkCount (Ioo 0 (n:ℝ)) K p).toReal/(n:ℝ)) atTop
      (𝓝 (poissonBackwardGapIntensity.real K)) := by
  filter_upwards [ae_eventually_lower_backwardGapMarkRate hK,
    ae_eventually_lower_backwardGapMarkRate hK.compl,ae_tendsto_poissonLineSwitchRate_nat]
    with p hLow hComp hTotal
  let d := poissonBackwardGapIntensity.real K
  let e := poissonBackwardGapIntensity.real Kᶜ
  have hSum : d+e = 4/Real.pi := by
    change (poissonBackwardGapIntensity K).toReal + (poissonBackwardGapIntensity Kᶜ).toReal = _
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),measure_add_measure_compl hK,
      poissonBackwardGapIntensity_univ,ENNReal.toReal_ofReal (by positivity)]
  have hCountSum (n : ℕ) :
      (backwardGapMarkCount (Ioo 0 (n:ℝ)) K p).toReal/(n:ℝ) +
      (backwardGapMarkCount (Ioo 0 (n:ℝ)) Kᶜ p).toReal/(n:ℝ) =
        (poissonLineSwitchCount (Ioo 0 (n:ℝ)) p).toReal/(n:ℝ) := by
    rw [← add_div,← ENNReal.toReal_add (backwardGapMarkCount_Ioo_lt_top 0 n K p).ne
      (backwardGapMarkCount_Ioo_lt_top 0 n Kᶜ p).ne,backwardGapMarkCount_add_compl measurableSet_Ioo hK]
  apply tendsto_order.mpr
  refine ⟨hLow,?_⟩
  intro x hx
  let ε := (x-d)/3
  have hε : 0 < ε := div_pos (sub_pos.mpr hx) (by norm_num)
  have hTop : 4/Real.pi < 4/Real.pi+ε := by linarith
  filter_upwards [(tendsto_order.mp hTotal).2 _ hTop,hComp (e-ε) (sub_lt_self _ hε)] with n hn hc
  change e-ε < (backwardGapMarkCount (Ioo 0 (n:ℝ)) Kᶜ p).toReal/(n:ℝ) at hc
  rw [← hCountSum n,← hSum] at hn
  dsimp only [ε] at hn hc
  linarith

theorem ae_tendsto_backwardGapMarkRate {K : Set ℝ≥0∞} (hK : MeasurableSet K) :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ (backwardGapMarkCount (Ioo 0 r) K p).toReal/r) atTop
      (𝓝 (poissonBackwardGapIntensity.real K)) := by
  filter_upwards [ae_tendsto_backwardGapMarkRate_nat hK] with p hp
  have hMono : Monotone (fun r : ℝ ↦ (backwardGapMarkCount (Ioo 0 r) K p).toReal) := by
    intro a b hab
    apply ENNReal.toReal_mono (backwardGapMarkCount_Ioo_lt_top 0 b K p).ne
    exact measure_mono (Set.prod_mono (Ioo_subset_Ioo_right hab) Subset.rfl)
  exact tendsto_realCount_div_of_nat hMono (fun _ ↦ ENNReal.toReal_nonneg) hp

theorem ae_tendsto_backwardGapMarkRate_family {I : Type*} [Countable I]
    (K : I → Set ℝ≥0∞) (hK : ∀ i, MeasurableSet (K i)) :
    ∀ᵐ p ∂law, ∀ i, Tendsto (fun r : ℝ ↦ (backwardGapMarkCount (Ioo 0 r) (K i) p).toReal/r)
      atTop (𝓝 (poissonBackwardGapIntensity.real (K i))) :=
  ae_all_iff.mpr fun i ↦ ae_tendsto_backwardGapMarkRate (hK i)

end NHBandPoisson.PlanarPoissonSample
