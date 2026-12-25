module

public import NHBandPoisson.UnitDyadicPathCompact
public import Mathlib.MeasureTheory.Measure.Tight

/-! Uniform control of path oscillations and compact ranges gives
tightness in the uniform topology. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology BoundedContinuousFunction

namespace NHBandPoisson

variable {E : Type*} [MetricSpace E]

def unitPathOscillation (δ ε : ℝ) : Set C(unitInterval,E) :=
  {f | ∃ s t : unitInterval,dist s t≤δ ∧ ε<dist (f s) (f t)}

theorem unitPathOscillation_mono {δ Δ ε : ℝ} (h : δ≤Δ) :
    unitPathOscillation (E:=E) δ ε⊆unitPathOscillation Δ ε :=
  fun _ ⟨s,t,hst,hLarge⟩ ↦ ⟨s,t,hst.trans h,hLarge⟩

theorem isOpen_unitPathOscillation (δ ε : ℝ) : IsOpen (unitPathOscillation (E:=E) δ ε) := by
  have h : unitPathOscillation (E:=E) δ ε=
      ⋃ s : unitInterval,⋃ t : unitInterval,⋃ (_ : dist s t≤δ),
        {f : C(unitInterval,E) | ε<dist (f s) (f t)} := by
    ext f
    constructor
    · rintro ⟨s,t,hst,hLarge⟩
      exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨hst,hLarge⟩⟩⟩
    · intro hf
      obtain ⟨s,hs⟩ := mem_iUnion.mp hf
      obtain ⟨t,ht⟩ := mem_iUnion.mp hs
      obtain ⟨hst,hLarge⟩ := mem_iUnion.mp ht
      exact ⟨s,t,hst,hLarge⟩
  rw [h]
  exact isOpen_iUnion fun s ↦ isOpen_iUnion fun t ↦ isOpen_iUnion fun _ ↦
    isOpen_lt continuous_const ((continuous_eval_const s).dist (continuous_eval_const t))

theorem tendsto_measure_unitPathOscillation_dyadic [MeasurableSpace C(unitInterval,E)]
    [OpensMeasurableSpace C(unitInterval,E)] (μ : Measure C(unitInterval,E)) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n : ℕ ↦ μ (unitPathOscillation (((2:ℝ)⁻¹)^n) ε)) atTop (𝓝 0) := by
  let δ (n : ℕ) := ((2:ℝ)⁻¹)^n
  let A (n : ℕ) := unitPathOscillation (E:=E) (δ n) ε
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hA : Antitone A := fun n m h ↦ unitPathOscillation_mono
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
  have hEmpty : (⋂ n,A n)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have hU : UniformContinuous f := uniformContinuousOn_univ.mp
      (isCompact_univ.uniformContinuousOn_of_continuous f.continuous.continuousOn)
    obtain ⟨a,ha,hu⟩ := Metric.uniformContinuous_iff.mp hU ε hε
    obtain ⟨n,hn⟩ := (hδ.eventually (gt_mem_nhds ha)).exists
    obtain ⟨s,t,hst,hLarge⟩ := Set.mem_iInter.mp hf n
    exact (not_lt_of_ge (hu (hst.trans_lt hn)).le) hLarge
  have ht := tendsto_measure_iInter_atTop
    (μ:=μ) (s:=A) (fun n ↦ (isOpen_unitPathOscillation (δ n) ε).measurableSet.nullMeasurableSet)
    hA ⟨0,measure_ne_top _ _⟩
  rw [hEmpty,measure_empty] at ht
  exact ht

def unitPathModulusSet (K : Set E) (δ ε : ℕ→ℝ) : Set C(unitInterval,E) :=
  {f | (∀ t,f t∈K) ∧ ∀ n s t,dist s t≤δ n → dist (f s) (f t)≤ε n}

theorem isClosed_unitPathModulusSet {K : Set E} (hK : IsClosed K) (δ ε : ℕ→ℝ) :
    IsClosed (unitPathModulusSet K δ ε) := by
  have hValue : IsClosed {f : C(unitInterval,E) | ∀ t,f t∈K} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t ↦ hK.preimage (continuous_eval_const t)
  have hMod : IsClosed {f : C(unitInterval,E) | ∀ (n : ℕ) (s t : unitInterval),
      dist s t≤δ n → dist (f s) (f t)≤ε n} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
      isClosed_iInter fun _ ↦ isClosed_le
        ((continuous_eval_const s).dist (continuous_eval_const t)) continuous_const
  exact hValue.inter hMod

theorem isCompact_unitPathModulusSet {K : Set E} (hK : IsCompact K)
    (δ ε : ℕ→ℝ) (hδ : ∀ n,0<δ n) (hε : Tendsto ε atTop (𝓝 0)) :
    IsCompact (unitPathModulusSet K δ ε) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact unitInterval E
  let B := e.symm ⁻¹' unitPathModulusSet K δ ε
  have hEq (f : unitInterval →ᵇ E) (t : unitInterval) : e.symm f t=f t := rfl
  have hRange (f : unitInterval →ᵇ E) (t : unitInterval) (hf : f∈B) : f t∈K := hf.1 t
  have hClosed : IsClosed B := (isClosed_unitPathModulusSet hK.isClosed δ ε).preimage e.symm.continuous
  have hEqui : UniformEquicontinuous (fun (f : B) (t : unitInterval) ↦ f.val t) := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro a ha
    obtain ⟨n,hn⟩ := (hε.eventually (gt_mem_nhds ha)).exists
    refine ⟨δ n,hδ n,fun s t hst f ↦ ?_⟩
    have h := f.2.2 n s t hst.le
    rw [hEq,hEq] at h
    exact h.trans_lt hn
  have h := BoundedContinuousFunction.arzela_ascoli₂ _ hK B hClosed hRange hEqui.equicontinuous
  have he : e.symm '' B=unitPathModulusSet K δ ε := image_preimage_eq _ e.symm.surjective
  rw [← he]
  exact h.image e.symm.continuous

set_option maxHeartbeats 5700000 in
theorem isTightMeasureSet_range_of_uniform_path_oscillation {J : Type*}
    [MeasurableSpace C(unitInterval,E)]
    (P : J→Measure C(unitInterval,E)) {K : Set E} (hK : IsCompact K)
    (hRange : ∀ j,∀ᵐ f ∂P j,∀ t,f t∈K)
    (hOsc : ∀ (ε : ℝ),0<ε → ∀ η : ℝ≥0∞,0<η →
      ∃ δ>0,∀ j,P j (unitPathOscillation δ ε)≤η) :
    IsTightMeasureSet (range P) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro a ha
  let ε (n : ℕ) : ℝ := (2:ℝ)⁻¹^n
  let η (n : ℕ) : ℝ≥0∞ := a*((2:ℝ≥0∞)⁻¹)^(n+1)
  have hε (n : ℕ) : 0<ε n := by unfold ε; positivity
  have hη (n : ℕ) : 0<η n := ENNReal.mul_pos ha.ne' (pow_ne_zero _ (by norm_num))
  choose δ hδ hBound using fun n ↦ hOsc (ε n) (hε n) (η n) (hη n)
  have hE : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨unitPathModulusSet K δ ε,isCompact_unitPathModulusSet hK δ ε hδ hE,?_⟩
  rintro μ ⟨j,rfl⟩
  have hSub : (unitPathModulusSet K δ ε)ᶜ≤ᵐ[P j] ⋃ n,unitPathOscillation (δ n) (ε n) := by
    filter_upwards [hRange j] with f hf hBad
    change ¬((∀ t,f t∈K) ∧ ∀ n s t,dist s t≤δ n → dist (f s) (f t)≤ε n) at hBad
    have h : ¬(∀ n s t,dist s t≤δ n → dist (f s) (f t)≤ε n) :=
      fun h ↦ hBad ⟨hf,h⟩
    push Not at h
    obtain ⟨n,s,t,hst,hLarge⟩ := h
    exact mem_iUnion.mpr ⟨n,s,t,hst,hLarge⟩
  calc
    _ ≤ P j (⋃ n,unitPathOscillation (δ n) (ε n)) := measure_mono_ae hSub
    _ ≤ ∑' n,P j (unitPathOscillation (δ n) (ε n)) := measure_iUnion_le _
    _ ≤ ∑' n,η n := ENNReal.tsum_le_tsum fun n ↦ hBound n j
    _ = a := by
      simp only [η,ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv,
        ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0) ENNReal.ofNat_ne_top,mul_one]

set_option maxHeartbeats 4200000 in
theorem isTightMeasureSet_range_of_eventual_path_oscillation
    [MeasurableSpace C(unitInterval,E)] [OpensMeasurableSpace C(unitInterval,E)]
    (P : ℕ→Measure C(unitInterval,E)) [∀ n,IsFiniteMeasure (P n)] {K : Set E} (hK : IsCompact K)
    (hRange : ∀ j,∀ᵐ f ∂P j,∀ t,f t∈K)
    (hOsc : ∀ (ε : ℝ),0<ε → ∀ η : ℝ≥0∞,0<η →
      ∃ δ>0,∀ᶠ j in atTop,P j (unitPathOscillation δ ε)≤η) :
    IsTightMeasureSet (range P) := by
  apply isTightMeasureSet_range_of_uniform_path_oscillation P hK hRange
  intro ε hε η hη
  obtain ⟨a,ha,hTail⟩ := hOsc ε hε η hη
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hTail
  let b (m : ℕ) := ((2:ℝ)⁻¹)^m
  have hB : Tendsto b atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hPre (j : Fin N) : ∀ᶠ n in atTop,P j.val (unitPathOscillation (b n) ε)≤η :=
    ((tendsto_measure_unitPathOscillation_dyadic (P j.val) hε).eventually
      (gt_mem_nhds hη)).mono fun _ h ↦ h.le
  obtain ⟨m,hm⟩ := ((hB.eventually (gt_mem_nhds ha)).and (eventually_all.mpr hPre)).exists
  refine ⟨b m,by unfold b; positivity,fun j ↦ ?_⟩
  by_cases hj : j<N
  · exact hm.2 ⟨j,hj⟩
  · exact (measure_mono (unitPathOscillation_mono hm.1.le)).trans (hN j (le_of_not_gt hj))

end NHBandPoisson
