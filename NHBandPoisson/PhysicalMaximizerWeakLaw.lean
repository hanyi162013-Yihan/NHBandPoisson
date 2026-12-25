module

public import NHBandPoisson.PhysicalMaximizerLaplaceComparison
public import NHBandPoisson.PhysicalBarycenterWeakLaw

/-! Maximal-mass block locations have the same joint weak limit as
the barycenters on the localized periodic spectrum. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Set
open scoped Topology NNReal

namespace NHBandPoisson

open FiniteBorelObservation

theorem tendsto_integral_abs_maximizerLaplace_sub_barycenter
    (hMax : BulkPeriodicEigenvectorMaximizersAgree)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ)
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (f : Test OrientedBarycenterPoint) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦
      ∫ A,|(laplace (periodicMaximizerObservation (s n) (z n) B A) f:ℝ)-
        (laplace (periodicBarycenterObservation (s n) (z n) B A) f:ℝ)| ∂matrixLaw (W n) (L n)) atTop (𝓝 0) := by
  intro s
  have hNmean := tendsto_integral_scaledBandWindowCount_of_mean_limit matrixLaw bulkMeanDensityLimit hMean
    hδ hδ' W L hW hL hN hScale z hz hB hBb
  have hv : 0≤(volume : Measure ℂ).real B := measureReal_nonneg
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let ξ := η/(8*((volume : Measure ℂ).real B+1))
  have hξ : 0<ξ := by unfold ξ; positivity
  obtain ⟨dR,hdR,hR⟩ := exists_locationSections_uniformModulus hBb (barycenterLaplaceSection f false) hξ
  obtain ⟨dL,hdL,hLeft⟩ := exists_locationSections_uniformModulus hBb (barycenterLaplaceSection f true) hξ
  let d := min dR dL
  have hd : 0<d := lt_min hdR hdL
  have hMod (b : Bool) : ∀ w∈B,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,|x-y|≤d →
      |barycenterLaplaceSection f b (w,x)-barycenterLaplaceSection f b (w,y)|≤ξ := by
    intro w hw x hx y hy hNear
    cases b
    · exact hR w hw x hx y hy (hNear.trans (min_le_left _ _))
    · exact hLeft w hw x hx y hy (hNear.trans (min_le_right _ _))
  have hFail := hMax δ hδ hδ' W L hW hL hN hScale z hz B hB hBb d hd
  have hNb := (tendsto_order.mp hNmean).2 (volume.real B+1) (lt_add_of_pos_right _ zero_lt_one)
  have hFb := (tendsto_order.mp hFail).2 (η/4) (by positivity)
  have hMul : (2*ξ)*(volume.real B+1)=η/4 := by
    have hpos : (volume : Measure ℂ).real B+1≠0 := by positivity
    unfold ξ
    field_simp
    norm_num
  filter_upwards [hNb,hFb] with n hn hfn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ ↦ abs_nonneg _))]
  have hErr := integral_abs_maximizerLaplace_sub_barycenter_le (hW n)
    ((by decide : 0<4).trans_le (hL n)) (s n) (z n) hB hξ.le f hMod
  have hCount : (2*ξ)*(∫ A,(scaledBandWindowCount (s n) (z n) B A:ℝ) ∂matrixLaw (W n) (L n))≤η/4 :=
    (mul_le_mul_of_nonneg_left hn.le (by positivity : 0≤2*ξ)).trans_eq hMul
  exact (hErr.trans_lt (add_lt_add_of_le_of_lt hCount hfn)).trans (by linarith)

theorem tendsto_maximizerLaplace_sub_barycenter
    (hMax : BulkPeriodicEigenvectorMaximizersAgree)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ)
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (f : Test OrientedBarycenterPoint) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦
      (∫ A,(laplace (periodicMaximizerObservation (s n) (z n) B A) f:ℝ) ∂matrixLaw (W n) (L n))-
      (∫ A,(laplace (periodicBarycenterObservation (s n) (z n) B A) f:ℝ) ∂matrixLaw (W n) (L n))) atTop (𝓝 0) := by
  intro s
  have hAbs := tendsto_integral_abs_maximizerLaplace_sub_barycenter hMax hMean
    hδ hδ' W L hW hL hN hScale z hz hB hBb f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hAbs ε hε] with n hn
  change dist (∫ A,|(laplace (periodicMaximizerObservation (s n) (z n) B A) f:ℝ)-
    (laplace (periodicBarycenterObservation (s n) (z n) B A) f:ℝ)| ∂matrixLaw (W n) (L n)) 0<ε at hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ ↦ abs_nonneg _))] at hn
  let μ := matrixLaw (W n) (L n)
  let F (A : BandMatrix (W n) (L n)) := (laplace (periodicMaximizerObservation (s n) (z n) B A) f:ℝ)
  let G (A : BandMatrix (W n) (L n)) := (laplace (periodicBarycenterObservation (s n) (z n) B A) f:ℝ)
  have hM : Measurable (fun q : BarycenterObservation ↦ (laplace q f:ℝ)) :=
    (continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)).measurable
  change dist ((∫ A,F A ∂μ)-(∫ A,G A ∂μ)) 0<ε
  rw [Real.dist_eq,sub_zero]
  exact (abs_integral_sub_le_integral_abs μ
    (hM.comp (measurable_periodicMaximizerObservation (s n) (z n) hB))
    (hM.comp (measurable_periodicBarycenterObservation (s n) (z n) hB))
    (fun _ ↦ Subtype.property _) (fun _ ↦ Subtype.property _)).trans_lt hn

def BulkPeriodicMaximizerWeakLawLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,∀ hB : MeasurableSet B,∀ hBb : Bornology.IsBounded B,
        let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
        Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
          (measurable_periodicMaximizerObservation (s n) (z n) hB)) atTop
          (𝓝 (boundedWindowBarycenterPoissonObservationLaw B hBb))

theorem bulkPeriodicMaximizerWeakLawLimit_of_barycenter
    (hWeak : BulkPeriodicBarycenterWeakLawLimit) (hMax : BulkPeriodicEigenvectorMaximizersAgree)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) : BulkPeriodicMaximizerWeakLawLimit := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb s
  apply tendsto_of_laplace (boundedWindowBarycenterPoissonObservationLaw_innerRegular B hBb)
  intro f
  let T : C(BarycenterObservation,Icc (0:ℝ) 1) :=
    ⟨fun p ↦ laplace p f,(continuous_apply f).comp continuous_laplace⟩
  let F : BoundedContinuousFunction BarycenterObservation ℝ :=
    (BoundedContinuousFunction.mkOfCompact ⟨Subtype.val,continuous_subtype_val⟩).compContinuous T
  let μ n := matrixLaw (W n) (L n)
  let Q := boundedWindowBarycenterPoissonObservationLaw B hBb
  let H n := periodicBarycenterObservation (W:=W n) (L:=L n) (s n) (z n) B
  let G n := periodicMaximizerObservation (W:=W n) (L:=L n) (s n) (z n) B
  have hH n : Measurable (H n) := measurable_periodicBarycenterObservation (s n) (z n) hB
  have hG n : Measurable (G n) := measurable_periodicMaximizerObservation (s n) (z n) hB
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hWeak δ hδ hδ' W L hW hL hN hScale z hz B hB hBb) F
  have hI n : (∫ p,F p ∂observationLaw (μ n) (hH n))=
      ∫ A,(laplace (H n A) f:ℝ) ∂μ n :=
    integral_map (μ:=μ n) (hH n).aemeasurable F.continuous.measurable.aestronglyMeasurable
  change Tendsto (fun n ↦ ∫ p,F p ∂observationLaw (μ n) (hH n)) atTop (𝓝 (∫ p,F p ∂Q)) at hT
  simp_rw [hI] at hT
  have hDiff := tendsto_maximizerLaplace_sub_barycenter hMax hMean hδ hδ' W L hW hL hN hScale z hz hB hBb f
  change Tendsto (fun n ↦ (∫ A,(laplace (G n A) f:ℝ) ∂μ n)-(∫ A,(laplace (H n A) f:ℝ) ∂μ n))
    atTop (𝓝 0) at hDiff
  have hFinal := hDiff.add hT
  simp only [sub_add_cancel,zero_add] at hFinal
  change Tendsto (fun n ↦ ∫ p,F p ∂observationLaw (μ n) (hG n)) atTop (𝓝 (∫ p,F p ∂Q))
  exact hFinal.congr (fun n ↦ (integral_map (μ:=μ n) (hG n).aemeasurable
    F.continuous.measurable.aestronglyMeasurable).symm)

end NHBandPoisson
