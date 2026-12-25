module

public import NHBandPoisson.ProportionalOpenPartitionLimit
public import NHBandPoisson.PoissonPartitionWindowMass
public import NHBandPoisson.ConfigurationWindowCountComparison

/-! The actual periodic spectrum and the superposed subpath spectra
agree asymptotically on counts in every bounded Borel window. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 1800000 in
theorem tendsto_integral_abs_ringPartitionBorelCountDifference
    {I : Type*} [Fintype I]
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (P : ∀ n,OpenPathPartition (L n))
    (e : ∀ n,I ≃ (P n).Leaf) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (p : I → Ioi (0:ℝ))
    (hP : ∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ)))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    Tendsto (fun n ↦
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      ∫ A : BandMatrix (W n) (L n),|(scaledBandWindowCount s (z n) B A:ℝ)-
        ((P n).unfoldedRingLeafWindowCountVector s (z n) (fun _ : Unit ↦ B) A ():ℝ)|
        ∂matrixLaw (W n) (L n)) atTop (𝓝 0) := by
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,_,_,_,_,M,_,hOpen,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  let N n := W n*L n
  let s n := Real.sqrt ((N n:ℝ)*bulkMeanDensityLimit (W n) (z n))
  let Ω n := BandMatrix (W n) (L n)
  let μ (n : ℕ) : Measure (Ω n) := matrixLaw (W n) (L n)
  let X (n : ℕ) (A : Ω n) j := (s n:ℂ)*(orderedEigenvalues A j-z n)
  let Y (n : ℕ) (A : Ω n) := (P n).unfoldedRingLeafEigenvalues (s n) (z n) A
  have hX n : Measurable (X n) := measurable_unfoldedRingEigenvalues (s n) (z n)
  have hY n : Measurable (Y n) := (P n).measurable_unfoldedRingLeafEigenvalues _ _
  have hL₀ n : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hNr n : 0<(N n:ℝ) := by exact_mod_cast Nat.mul_pos (Nat.succ_le_iff.mp (hW n)) (hL₀ n)
  have hs n : 0<s n := Real.sqrt_pos_of_pos (mul_pos (hNr n) (hc.trans_le (hν _ (hW n) _ (hz n))))
  have hsN n : c*(N n:ℝ)≤(s n)^2 := by
    rw [show (s n)^2=(N n:ℝ)*bulkMeanDensityLimit (W n) (z n) from
      Real.sq_sqrt (mul_nonneg (hNr n).le (hc.le.trans (hν _ (hW n) _ (hz n)))),mul_comm c]
    exact mul_le_mul_of_nonneg_left (hν _ (hW n) _ (hz n)) (hNr n).le
  have hsTop : Tendsto s atTop atTop := tendsto_atTop.mpr fun K ↦ by
    filter_upwards [eventually_bulkUnfolding_ge_of_densityLower hc W L hW hN hν K] with n hn
    exact hn (z n) (hz n)
  let k n := poissonPathBlocks (N n)
  obtain ⟨hTop,_,hKRatio,hSizes⟩ := poissonCollarBlocks_scale (a:=1) zero_lt_one W L hW hL hN hScale
  have hLeaf := eventually_partition_minimumLength_of_proportions L k P e hL₀ p hP hKRatio
  have hSizes' : ∀ᶠ n in atTop,(P n).minimumLength 1 ∧ ∀ i : (P n).Leaf,M≤(P n).leafLength i := by
    filter_upwards [hLeaf,hSizes,hTop.eventually_ge_atTop (max M 1)] with n hn hk hMax
    have hKbound : max M 1≤k n := hMax.trans (by exact hk.2.1.trans' (by omega))
    refine ⟨(P n).minimumLength_mono ((le_max_right _ _).trans hKbound) hn,fun i ↦ ?_⟩
    exact ((le_max_left _ _).trans hKbound).trans ((P n).leafLength_ge_of_minimumLength hn i)
  have hArea R (hR : 0<R) : ∃ D≥0,∀ᶠ n in atTop,∀ T : Set ℂ,
      MeasurableSet T→T⊆closedBall (0:ℂ) R →
      (∫ A,(∑ j,T.indicator (1:ℂ→ℝ) (X n A j))+
        (∑ j,T.indicator (1:ℂ→ℝ) (Y n A j)) ∂μ n)≤D*volume.real T := by
    obtain ⟨D,hD,h⟩ := exists_poissonPartition_windowMean_upper hδ hδ' hc hC hOpen W L s P hs hsN hsTop
      hW hL hN (singleCutBandwidthScale_of_poisson hN hScale) hSizes' hR.le
    refine ⟨D,hD,h.mono ?_⟩
    exact fun n hn T hT hTR ↦ hn (z n) (hz n) T hT hTR
  have hDiff R (hR : 0<R) r (hr : 0<r) (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ n in atTop,∀ u : ℂ,‖u‖≤R →
        (∫ A,|configurationDiskCount (X n A) u r-configurationDiskCount (Y n A) u r| ∂μ n)≤ε := by
    filter_upwards [eventually_proportionalPartition_diskCounts_close hδ hδ' hc W L P e hW hL hN hScale
      hν p hP R r hR hr hε] with n hn u hu
    exact hn (z n) (hz n) u hu
  have h := tendsto_integral_abs_configurationWindowCount_sub_zero μ X Y hX hY hArea hDiff hB hBb
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  change (∫ A,|(∑ j,B.indicator (1:ℂ→ℝ) (X n A j))-(∑ j,B.indicator (1:ℂ→ℝ) (Y n A j))| ∂μ n)=
    ∫ A,|(scaledBandWindowCount (s n) (z n) B A:ℝ)-
      ((P n).unfoldedRingLeafWindowCountVector (s n) (z n) (fun _ : Unit ↦ B) A ():ℝ)| ∂μ n
  apply integral_congr_ae
  refine ae_of_all _ fun A ↦ ?_
  change |(∑ j,B.indicator (1:ℂ→ℝ) (X n A j))-(∑ j,B.indicator (1:ℂ→ℝ) (Y n A j))|=
    |(scaledBandWindowCount (s n) (z n) B A:ℝ)-
      ((P n).unfoldedRingLeafWindowCountVector (s n) (z n) (fun _ : Unit ↦ B) A ():ℝ)|
  rw [scaledBandWindowCount_cast_eq_sum,(P n).unfoldedRingLeafWindowCountVector_cast_eq_sum]

end NHBandPoisson
