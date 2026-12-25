module

public import NHBandPoisson.PhysicalBarycenterZeroAreaCounts
public import NHBandPoisson.PlanarBorelWindowApproximation

/-! In spectral and location rectangles the spectral side can be any
bounded Borel set. Only the location boundary must be null. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal symmDiff

namespace NHBandPoisson

universe u

def BulkPeriodicBarycenterBorelRectangleCountVariation : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,
        ∀ (I : Type u) [Fintype I],∀ (b : I→Bool) (S : I→Set ℂ) (T : I→Set ℝ),
          (∀ i,MeasurableSet (S i)) → (∀ i,Bornology.IsBounded (S i)) →
          (∀ i,MeasurableSet (T i)) → (∀ i,uniformBlockLocationLaw (frontier (T i))=0) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let D i := barycenterRectangle (b i) (S i) (T i)
          TendstoUniformly (fun n A ↦ ((matrixLaw (W n) (L n)).map
            (fun M i ↦ periodicBarycenterCount (s n) (z n) B (D i) M)).real A)
            (fun A ↦ ((boundedWindowBarycenterPoissonSampleLaw B hBb:Measure _).map
              (fun p i ↦ barycenterPoissonCount (D i) p)).real A) atTop

theorem exists_compactBorelSpectralFamily_symmDiff_le
    {I : Type*} [Fintype I] (S : I→Set ℂ)
    (hS : ∀ i,MeasurableSet (S i)) (hSb : ∀ i,Bornology.IsBounded (S i)) {η : ℝ} (hη : 0<η) :
    ∃ C : I→Set ℂ,(∀ i,IsCompact (C i)) ∧ (∀ i,(volume : Measure ℂ) (frontier (C i))=0) ∧
      MeasurableSet (⋃ i,S i∆C i) ∧ Bornology.IsBounded (⋃ i,S i∆C i) ∧
        (volume : Measure ℂ).real (⋃ i,S i∆C i)≤η := by
  let r := η/((Fintype.card I:ℝ)+1)
  have hr : 0<r := by unfold r; positivity
  have hR (i : I) := exists_compact_areaNullFrontier_symmDiff_lt (hS i)
    (FinitePlanarPoisson.boundedWindow_volume_lt_top (hSb i)).ne isOpen_univ (subset_univ (S i))
    (ε:=ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr).ne'
  choose C hC hC₀ hCU hCr using hR
  let E := ⋃ i,S i∆C i
  have hE : MeasurableSet E := MeasurableSet.iUnion (fun i ↦ (hS i).symmDiff (hC i).measurableSet)
  have hMb (i : I) : Bornology.IsBounded (S i∆C i) :=
    ((hSb i).union (hC i).isBounded).subset symmDiff_subset_union
  have hEb : Bornology.IsBounded E := Bornology.isBounded_iUnion.mpr hMb
  have hEr : (volume : Measure ℂ).real E≤η := by
    have hTerm (i : I) : (volume : Measure ℂ).real (S i∆C i)≤r := by
      have hF := (FinitePlanarPoisson.boundedWindow_volume_lt_top (hMb i)).ne
      have hLt := (ENNReal.toReal_lt_toReal hF ENNReal.ofReal_ne_top).mpr (hCr i)
      exact hLt.le.trans_eq (ENNReal.toReal_ofReal hr.le)
    refine (measureReal_iUnion_fintype_le (μ:=(volume : Measure ℂ)) (fun i ↦ S i∆C i)).trans ?_
    calc
      _ ≤ ∑ _ : I,r := Finset.sum_le_sum fun i _ ↦ hTerm i
      _ = (Fintype.card I:ℝ)*r := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ ((Fintype.card I:ℝ)+1)*r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = η := by
        have hn : (Fintype.card I:ℝ)+1≠0 := by positivity
        unfold r
        field_simp
  exact ⟨C,hC,hC₀,hE,hEb,hEr⟩

set_option maxHeartbeats 2600000 in
theorem bulkPeriodicBarycenterBorelRectangleCountVariation_of_counts_mean
    (hCount : BulkPeriodicBarycenterCountVariationLimit.{u})
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicBarycenterBorelRectangleCountVariation.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb I _ b S T hS hSb hT hT₀ s D
  by_cases hZero : (volume : Measure ℂ).real B=0
  · exact tendstoUniformly_periodicBarycenterCount_of_zero_area hMean hδ hδ' W L hW hL hN hScale z hz
      hB hBb hZero D (fun i ↦ measurableSet_barycenterRectangle (b i) (hS i) (hT i))
  have hArea : 0<(volume : Measure ℂ).real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hZero)
  apply Metric.tendstoUniformly_iff.mpr
  intro η hη
  obtain ⟨C,hC,hC₀,hE,hEb,hEr⟩ := exists_compactBorelSpectralFamily_symmDiff_le S hS hSb
    (η:=η/8) (by positivity)
  let E := ⋃ i,S i∆C i
  let A i := barycenterRectangle (b i) (C i) (T i)
  have hV := hCount δ hδ hδ' W L hW hL hN hScale z hz B hB hBb I A
    (fun i ↦ measurableSet_barycenterRectangle (b i) (hC i).measurableSet (hT i))
    (fun i b' ↦ boundedWindowBarycenterPositionLaw_rectangle_frontier_null hBb hArea (hC₀ i) (hT₀ i) (b i) b')
  have hNmean := tendsto_integral_scaledBandWindowCount_of_mean_limit matrixLaw bulkMeanDensityLimit
    hMean hδ hδ' W L hW hL hN hScale z hz hE hEb
  have hNb := (tendsto_order.mp hNmean).2 (volume.real E+η/8) (lt_add_of_pos_right _ (by positivity))
  have hVb := Metric.tendstoUniformly_iff.mp hV (η/4) (by positivity)
  filter_upwards [hNb,hVb] with n hn hm R
  let μ := matrixLaw (W n) (L n)
  let ν := (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ)))
  let a₁ := (μ.map (fun M i ↦ periodicBarycenterCount (s n) (z n) B (D i) M)).real R
  let a₂ := (μ.map (fun M i ↦ periodicBarycenterCount (s n) (z n) B (A i) M)).real R
  let a₃ := (ν.map (fun p i ↦ barycenterPoissonCount (A i) p)).real R
  let a₄ := (ν.map (fun p i ↦ barycenterPoissonCount (D i) p)).real R
  have h₁ : |a₁-a₂|<η/4 := by
    have he := abs_periodicBarycenterRectangleCounts_sub_le μ (s n) (z n) hB b hS
      (fun i ↦ (hC i).measurableSet) hT R
    exact he.trans_lt (hn.trans_le (by linarith only [hEr]))
  have h₂ : |a₂-a₃|<η/4 := by simpa only [Real.dist_eq,abs_sub_comm a₂ a₃] using hm R
  have h₃ : |a₃-a₄|≤η/8 := by
    rw [abs_sub_comm]
    exact (abs_poissonBarycenterRectangleCounts_sub_le hBb b hS
      (fun i ↦ (hC i).measurableSet) hT R hEb).trans hEr
  rw [dist_comm]
  change dist a₁ a₄<η
  rw [Real.dist_eq]
  have he := (abs_sub_le a₁ a₂ a₄).trans (add_le_add le_rfl (abs_sub_le a₂ a₃ a₄))
  linarith only [he,h₁,h₂,h₃,hη]

end NHBandPoisson
