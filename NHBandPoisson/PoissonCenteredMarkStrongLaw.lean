module

public import NHBandPoisson.PoissonCenteredMarkClippedFrequencies
public import NHBandPoisson.PoissonSwitchStrongLaw

/-! Mark counts divided by the observation length converge almost
surely to the intensity of the specified Borel mark set. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

private theorem clippedCenteredMarkPartialSum_le {p : State}
    (hP : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop)
    {K : Set (ℂ × ℂ)} (hK : MeasurableSet K) (M n : ℕ)
    (hUnit : ∀ j : ℕ, (poissonUnitCenteredMarkCount (j:ℝ) K p : ℝ≥0∞) =
      poissonCenteredMarkCount (Ioo (j:ℝ) ((j:ℝ)+1)) K p) :
    partialObservationSum (fun j ↦ clippedUnitCenteredMarkCount M (j:ℝ) K) n p ≤
      (poissonCenteredMarkCount (Ioo 0 (n:ℝ)) K p).toReal := by
  let Q := poissonCenteredLineSwitchMeasure p
  let E (j : ℕ) := Ioo (j:ℝ) ((j:ℝ)+1) ×ˢ K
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
    have hN : (j:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    exact ⟨⟨(Nat.cast_nonneg j).trans_lt hT.1,hT.2.trans_le hN⟩,hq.2⟩
  have hTotal : (poissonCenteredMarkCount (Ioo 0 (n:ℝ)) K p) ≠ ∞ := by
    obtain ⟨k,hk⟩ := poissonCenteredMarkCount_Ioo_eq_nat hP 0 (n:ℝ) hK
    rw [hk]
    exact ENNReal.natCast_ne_top _
  have hMeasure : ∑ j ∈ Finset.range n, Q (E j) ≤ poissonCenteredMarkCount (Ioo 0 (n:ℝ)) K p := by
    rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hD hij) (fun _ _ ↦ measurableSet_Ioo.prod hK)]
    exact measure_mono hUnion
  calc
    _ ≤ ∑ j ∈ Finset.range n, (poissonUnitCenteredMarkCount (j:ℝ) K p : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      change ((min M (poissonUnitCenteredMarkCount (j:ℝ) K p) : ℕ) : ℝ) ≤
        (poissonUnitCenteredMarkCount (j:ℝ) K p : ℝ)
      exact_mod_cast min_le_right M (poissonUnitCenteredMarkCount (j:ℝ) K p)
    _ = (∑ j ∈ Finset.range n, Q (E j)).toReal := by
      have hEQ (j : ℕ) : Q (E j) = (poissonUnitCenteredMarkCount (j:ℝ) K p : ℝ≥0∞) := (hUnit j).symm
      simp only [hEQ,ENNReal.toReal_sum (fun _ _ ↦ ENNReal.natCast_ne_top _),ENNReal.toReal_natCast]
    _ ≤ _ := ENNReal.toReal_mono hTotal hMeasure

private theorem ae_eventually_lower_poissonCenteredMarkRate {K : Set (ℂ × ℂ)} (hK : MeasurableSet K) :
    ∀ᵐ p ∂law, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (poissonCenteredSwitchMarkIntensity K).toReal-ε <
        (poissonCenteredMarkCount (Ioo 0 (n:ℝ)) K p).toReal/(n:ℝ) := by
  filter_upwards [ae_tendsto_clippedUnitCenteredMarkAverage hK,
    ae_tendsto_radialSpectralPoint_dist_atTop 0,
    ae_all_iff.mpr (fun j : ℕ ↦ ae_poissonUnitCenteredMarkCount_eq (j:ℝ) hK)] with p hp hRad hUnit
  intro ε hε
  have h := (tendsto_order.mp (tendsto_integral_clippedUnitCenteredMarkCount hK)).1
    ((poissonCenteredSwitchMarkIntensity K).toReal-ε) (by linarith)
  obtain ⟨M,hM⟩ := h.exists
  filter_upwards [(tendsto_order.mp (hp M)).1 _ hM] with n hn
  have hP : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop := by
    simpa only [dist_zero_right] using hRad
  exact hn.trans_le (div_le_div_of_nonneg_right (clippedCenteredMarkPartialSum_le hP hK M n hUnit) (Nat.cast_nonneg n))

theorem poissonCenteredMarkCount_add_compl (T : Set ℝ) (hT : MeasurableSet T) {K : Set (ℂ × ℂ)}
    (hK : MeasurableSet K) (p : State) :
    poissonCenteredMarkCount T K p + poissonCenteredMarkCount T Kᶜ p =
      poissonCenteredMarkCount T univ p := by
  have hD : Disjoint (T ×ˢ K) (T ×ˢ Kᶜ) :=
    disjoint_left.mpr fun _ hp hq ↦ hq.2 hp.2
  unfold poissonCenteredMarkCount
  rw [← measure_union hD (hT.prod hK.compl),← Set.prod_union,union_compl_self]

theorem ae_tendsto_poissonCenteredMarkRate_nat {K : Set (ℂ × ℂ)} (hK : MeasurableSet K) :
    ∀ᵐ p ∂law, Tendsto (fun n : ℕ ↦ (poissonCenteredMarkCount (Ioo 0 (n:ℝ)) K p).toReal/(n:ℝ))
      atTop (𝓝 (poissonCenteredSwitchMarkIntensity K).toReal) := by
  filter_upwards [ae_eventually_lower_poissonCenteredMarkRate hK,
    ae_eventually_lower_poissonCenteredMarkRate hK.compl,ae_tendsto_poissonLineSwitchRate_nat,
    ae_map_fst_poissonCenteredLineSwitchMeasure,ae_tendsto_radialSpectralPoint_dist_atTop 0]
    with p hLow hComp hTotal hMap hRad
  let d := (poissonCenteredSwitchMarkIntensity K).toReal
  let e := (poissonCenteredSwitchMarkIntensity Kᶜ).toReal
  have hSum : d+e = 4/Real.pi := by
    change (poissonCenteredSwitchMarkIntensity K).toReal+(poissonCenteredSwitchMarkIntensity Kᶜ).toReal = _
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),measure_add_measure_compl hK,
      poissonCenteredSwitchMarkIntensity_univ,ENNReal.toReal_ofReal (by positivity)]
  have hCountSum (n : ℕ) :
      (poissonCenteredMarkCount (Ioo 0 (n:ℝ)) K p).toReal/(n:ℝ) +
      (poissonCenteredMarkCount (Ioo 0 (n:ℝ)) Kᶜ p).toReal/(n:ℝ) =
        (poissonLineSwitchCount (Ioo 0 (n:ℝ)) p).toReal/(n:ℝ) := by
    have hP : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop := by
      simpa only [dist_zero_right] using hRad
    obtain ⟨k,hk⟩ := poissonCenteredMarkCount_Ioo_eq_nat hP 0 (n:ℝ) hK
    obtain ⟨l,hl⟩ := poissonCenteredMarkCount_Ioo_eq_nat hP 0 (n:ℝ) hK.compl
    rw [← add_div,← ENNReal.toReal_add (hk.symm ▸ ENNReal.natCast_ne_top _)
      (hl.symm ▸ ENNReal.natCast_ne_top _),poissonCenteredMarkCount_add_compl _ measurableSet_Ioo hK]
    unfold poissonCenteredMarkCount
    simp only [Set.prod_eq,preimage_univ,inter_univ]
    rw [← Measure.map_apply measurable_fst measurableSet_Ioo,hMap]
    rfl
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have h := hLow (d-x) (sub_pos.mpr hx)
    change ∀ᶠ n : ℕ in atTop, d-(d-x) <
      (poissonCenteredMarkCount (Ioo 0 (n:ℝ)) K p).toReal/(n:ℝ) at h
    simpa only [sub_sub_cancel] using h
  · intro x hx
    let ε := (x-d)/3
    have hε : 0 < ε := div_pos (sub_pos.mpr hx) (by norm_num)
    have hTop : 4/Real.pi < 4/Real.pi+ε := by linarith
    filter_upwards [(tendsto_order.mp hTotal).2 _ hTop,hComp ε hε] with n hn hc
    change e-ε < (poissonCenteredMarkCount (Ioo 0 (n:ℝ)) Kᶜ p).toReal/(n:ℝ) at hc
    rw [← hCountSum n,← hSum] at hn
    dsimp only [ε] at hn hc
    linarith

theorem ae_tendsto_poissonCenteredMarkRate {K : Set (ℂ × ℂ)} (hK : MeasurableSet K) :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ (poissonCenteredMarkCount (Ioo 0 r) K p).toReal/r)
      atTop (𝓝 (poissonCenteredSwitchMarkIntensity K).toReal) := by
  filter_upwards [ae_tendsto_poissonCenteredMarkRate_nat hK,ae_tendsto_radialSpectralPoint_dist_atTop 0] with p hp hRad
  have hP : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop := by
    simpa only [dist_zero_right] using hRad
  have hMono : Monotone (fun r : ℝ ↦ (poissonCenteredMarkCount (Ioo 0 r) K p).toReal) := by
    intro a b hab
    obtain ⟨k,hk⟩ := poissonCenteredMarkCount_Ioo_eq_nat hP 0 b hK
    apply ENNReal.toReal_mono (hk.symm ▸ ENNReal.natCast_ne_top _)
    exact measure_mono (Set.prod_mono (Ioo_subset_Ioo_right hab) Subset.rfl)
  exact tendsto_realCount_div_of_nat hMono (fun _ ↦ ENNReal.toReal_nonneg) hp

theorem ae_tendsto_poissonCenteredMarkRate_family {I : Type*} [Countable I]
    (K : I → Set (ℂ × ℂ)) (hK : ∀ i, MeasurableSet (K i)) :
    ∀ᵐ p ∂law, ∀ i, Tendsto (fun r : ℝ ↦ (poissonCenteredMarkCount (Ioo 0 r) (K i) p).toReal/r)
      atTop (𝓝 (poissonCenteredSwitchMarkIntensity (K i)).toReal) :=
  ae_all_iff.mpr fun i ↦ ae_tendsto_poissonCenteredMarkRate (hK i)

end NHBandPoisson.PlanarPoissonSample
