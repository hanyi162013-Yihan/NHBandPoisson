module

public import NHBandPoisson.BarycenterConditionedRectangleError

/-! Conditional count laws allow arbitrary bounded Borel spectral
sides of location rectangles. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Topology ENNReal NNReal symmDiff

namespace NHBandPoisson

universe u

def BulkPeriodicBarycenterConditionedBorelRectangleCountVariation : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,0<volume.real B → ∀ m : ℕ,
        ∀ (I : Type u) [Fintype I],∀ (b : I→Bool) (S : I→Set ℂ) (T : I→Set ℝ),
          (∀ i,MeasurableSet (S i)) → (∀ i,Bornology.IsBounded (S i)) →
          (∀ i,MeasurableSet (T i)) → (∀ i,uniformBlockLocationLaw (frontier (T i))=0) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let Q n := matrixLaw (W n) (L n)
          let E n := {A : BandMatrix (W n) (L n) | scaledBandWindowCount (s n) (z n) B A=m}
          let μ n := normalizeMeasureOr (Q n) ((Q n).restrict (E n))
          let ν := Measure.infinitePi (fun _ : ℕ ↦ (boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ)))
          let D i := barycenterRectangle (b i) (S i) (T i)
          TendstoUniformly (fun n A ↦ ((μ n).map
            (fun M i ↦ periodicBarycenterCount (s n) (z n) B (D i) M)).real A)
            (fun A ↦ (ν.map (fun x i ↦ barycenterPoissonCount (D i) (m,x))).real A) atTop

set_option maxHeartbeats 3000000 in
theorem bulkPeriodicBarycenterConditionedBorelRectangleCountVariation_of_counts_mean
    (hCount : BulkPeriodicBarycenterConditionedCountVariationLimit.{u})
    (hDen : BulkPoissonBorelWindowCountVariationLimit matrixLaw bulkMeanDensityLimit)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicBarycenterConditionedBorelRectangleCountVariation.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea m I _ b S T hS hSb hT hT₀ s Q E μ ν D
  let d := (poissonMeasure (volume B).toNNReal).real {m}
  have hd : 0<d := poissonMeasure_real_singleton_pos m (by exact hArea)
  have hDenLimit : Tendsto (fun n ↦ (Q n).real (E n)) atTop (𝓝 d) := by
    have hV := tendstoUniformly_scaledBandWindowCount_of_borel_variation matrixLaw bulkMeanDensityLimit
      hDen hδ hδ' W L hW hL hN hScale z hz hB hBb
    have hM := hV.tendsto_at ({m}:Set ℕ)
    apply hM.congr
    intro n
    change ((Q n).map (scaledBandWindowCount (s n) (z n) B)).real {m}=(Q n).real (E n)
    rw [measureReal_def,Measure.map_apply (measurable_scaledBandWindowCount _ _ hB)
      (measurableSet_singleton m)]
    rfl
  apply Metric.tendstoUniformly_iff.mpr
  intro η hη
  let r := η*d/32
  have hr : 0<r := by unfold r; positivity
  obtain ⟨C,hC,hC₀,hU,hUb,hUr⟩ := exists_compactBorelSpectralFamily_symmDiff_le S hS hSb hr
  let U := ⋃ i,S i∆C i
  let A i := barycenterRectangle (b i) (C i) (T i)
  have hV := hCount δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea m I A
    (fun i ↦ measurableSet_barycenterRectangle (b i) (hC i).measurableSet (hT i))
    (fun i b' ↦ boundedWindowBarycenterPositionLaw_rectangle_frontier_null hBb hArea (hC₀ i) (hT₀ i) (b i) b')
  have hNmean := tendsto_integral_scaledBandWindowCount_of_mean_limit matrixLaw bulkMeanDensityLimit
    hMean hδ hδ' W L hW hL hN hScale z hz hU hUb
  have hNb := (tendsto_order.mp hNmean).2 (volume.real U+r) (lt_add_of_pos_right _ hr)
  have hDb := (tendsto_order.mp hDenLimit).1 (d/2) (by linarith only [hd])
  have hVb := Metric.tendstoUniformly_iff.mp hV (η/4) (by positivity)
  filter_upwards [hNb,hDb,hVb] with n hn hdn hm R
  let a₁ := ((μ n).map (fun M i ↦ periodicBarycenterCount (s n) (z n) B (D i) M)).real R
  let a₂ := ((μ n).map (fun M i ↦ periodicBarycenterCount (s n) (z n) B (A i) M)).real R
  let a₃ := (ν.map (fun x i ↦ barycenterPoissonCount (A i) (m,x))).real R
  let a₄ := (ν.map (fun x i ↦ barycenterPoissonCount (D i) (m,x))).real R
  have hP : 0<(Q n).real (E n) := (by positivity : 0<d/2).trans hdn
  have h₁ : |a₁-a₂|<η/8 := by
    have he := abs_periodicBarycenterRectangleCounts_sub_le (μ n) (s n) (z n) hB b hS
      (fun i ↦ (hC i).measurableSet) hT R
    refine (he.trans (integral_normalized_restrict_windowCount_le (Q n) (s n) (z n) hP hU)).trans_lt
      ((div_lt_iff₀ hP).mpr ?_)
    calc
      (∫ M,(scaledBandWindowCount (s n) (z n) U M:ℝ) ∂Q n) < volume.real U+r := hn
      _ ≤ 2*r := by linarith only [hUr]
      _ = η/8*(d/2) := by unfold r; ring
      _ < η/8*(Q n).real (E n) := mul_lt_mul_of_pos_left hdn (by positivity)
  have h₂ : |a₂-a₃|<η/4 := by simpa only [Real.dist_eq,abs_sub_comm a₂ a₃] using hm R
  have h₃ : |a₃-a₄|≤η/32 := by
    rw [abs_sub_comm]
    have he := abs_fixedBarycenterRectangleCounts_sub_le hBb hArea m b hS
      (fun i ↦ (hC i).measurableSet) hT R hUb
    refine he.trans ((div_le_div_of_nonneg_right hUr hd.le).trans_eq ?_)
    unfold r
    field_simp
  rw [dist_comm]
  change dist a₁ a₄<η
  rw [Real.dist_eq]
  have he := (abs_sub_le a₁ a₂ a₄).trans (add_le_add le_rfl (abs_sub_le a₂ a₃ a₄))
  linarith only [he,h₁,h₂,h₃,hη]

end NHBandPoisson
