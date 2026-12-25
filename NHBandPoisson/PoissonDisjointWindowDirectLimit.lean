module

public import NHBandPoisson.PoissonPartitionWindowMass
public import NHBandPoisson.RingPartitionWindowPoissonError
public import NHBandPoisson.PoissonUnfoldedRingWindowMean
public import NHBandPoisson.PoissonUniformWindowCountVariation

/-! A direct count proof for disjoint bounded Borel windows using the
finite-array total variation estimate and the Gaussian path moments. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 1600000 in
theorem tendstoUniformly_disjointWindowCountVectorLaw_of_bulkLower
    {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (hLower : ∀ W : ℕ,0<W→∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (W L : ℕ→ℕ) (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {I : Type*} [Fintype I] (B : I→Set ℂ)
    (hBm : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    TendstoUniformly (fun n S ↦ (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
      (s n) (z n) B).real S) (fun S ↦ (planarPoissonWindowCountVectorLaw B).real S) atTop := by
  intro s
  let ν (n : ℕ) := bulkMeanDensityLimit (W n) (z n)
  let τ (n : ℕ) := matrixLaw (W n) (L n)
  have hν (n : ℕ) : c≤ν n := hLower _ (Nat.succ_le_iff.mp (hW n)) _ (hz n)
  have hW₀ (n : ℕ) : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ (n : ℕ) : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ (n : ℕ) : 0<((W n*L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)
  obtain ⟨hs,hsTop,_⟩ := poisson_unfoldingScale hc W L ν hW hL hν hN hScale
  have hsN (n : ℕ) : c*((W n*L n:ℕ):ℝ)≤(s n)^2 := by
    have he : s n ^ 2=((W n*L n:ℕ):ℝ)*ν n :=
      Real.sq_sqrt (mul_nonneg (hN₀ n).le (hc.le.trans (hν n)))
    rw [he,mul_comm c]
    exact mul_le_mul_of_nonneg_left (hν n) (hN₀ n).le
  obtain ⟨C,hC,A,hA,D,hD,M,hUpper,hOpen,hHits⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨P,hSizes,_,hDiff⟩ := exists_poissonPartition_diskControl hδ hδ' hc hC M hOpen
    W L z ν hz hν hW hL hN hScale
  let U := ⋃ i,B i
  have hU : MeasurableSet U := MeasurableSet.iUnion hBm
  have hUb : Bornology.IsBounded U := Bornology.isBounded_iUnion.mpr hBb
  obtain ⟨R,hR,hUR⟩ := hUb.subset_ball_lt 0 (0:ℂ)
  let μ (n : ℕ) (l : (P n).Leaf) := openMatrixLaw (W n) ((P n).leafLength l)
  let F (n : ℕ) (A : BandMatrix (W n) (L n)) (i : I) := scaledBandWindowCount (s n) (z n) (B i) A
  let G (n : ℕ) := (P n).unfoldedRingLeafWindowCountVector (W:=W n) (s n) (z n) B
  let d (n : ℕ) (i : I) := (P n).ringLeafWindowCountGap (W n) (s n) (z n) (B i)
  let m (n : ℕ) (l : (P n).Leaf) := ∫ A,(scaledBandWindowCount (s n) (z n) U A:ℝ) ∂μ n l
  let e (n : ℕ) (l : (P n).Leaf) := ∫ A,multipleHitCount (scaledBandWindowCount (s n) (z n) U A:ℝ) ∂μ n l
  let q (i : I) := (volume (B i)).toNNReal
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) := fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)
  let Y (n : ℕ) (A : BandMatrix (W n) (L n)) := (P n).unfoldedRingLeafEigenvalues (s n) (z n) A
  have hX (n : ℕ) : Measurable (X n) := measurable_unfoldedRingEigenvalues _ _
  have hY (n : ℕ) : Measurable (Y n) := (P n).measurable_unfoldedRingLeafEigenvalues _ _
  have hLen : ∀ᶠ n in atTop,(P n).minimumLength 1 ∧ ∀ l : (P n).Leaf,M≤(P n).leafLength l := by
    filter_upwards [hSizes] with n hn
    refine ⟨(P n).minimumLength_mono (Nat.succ_le_iff.mpr hn.2.1) hn.2.2.1,?_⟩
    intro l
    exact hn.1.trans ((P n).leafLength_ge_of_minimumLength hn.2.2.1 l)
  have hArea (R' : ℝ) (hR' : 0<R') :
      ∃ D≥0,∀ᶠ n in atTop,∀ T : Set ℂ,MeasurableSet T→T⊆closedBall (0:ℂ) R' →
      (∫ A,(∑ j,T.indicator (1:ℂ→ℝ) (X n A j))+(∑ j,T.indicator (1:ℂ→ℝ) (Y n A j))
        ∂τ n)≤D*volume.real T := by
    obtain ⟨D,hD,hD'⟩ := exists_poissonPartition_windowMean_upper hδ hδ' hc hC hOpen
      W L s P hs hsN hsTop hW hL hN (singleCutBandwidthScale_of_poisson hN hScale) hLen hR'.le
    refine ⟨D,hD,?_⟩
    filter_upwards [hD'] with n hn
    exact hn (z n) (hz n)
  have hd (i : I) : Tendsto (fun n ↦ d n i) atTop (𝓝 0) := by
    have ht := tendsto_integral_abs_configurationWindowCount_sub_zero τ X Y hX hY hArea hDiff (hBm i) (hBb i)
    have hFsum (n : ℕ) (A : BandMatrix (W n) (L n)) :
        (∑ j,(B i).indicator (1:ℂ→ℝ) (X n A j))=(F n A i:ℝ) :=
      (scaledBandWindowCount_cast_eq_sum (s n) (z n) (B i) A).symm
    have hGsum (n : ℕ) (A : BandMatrix (W n) (L n)) :
        (∑ j,(B i).indicator (1:ℂ→ℝ) (Y n A j))=(G n A i:ℝ) :=
      ((P n).unfoldedRingLeafWindowCountVector_cast_eq_sum (s n) (z n) B A i).symm
    simp_rw [hFsum,hGsum] at ht
    exact ht
  have hm (i : I) :
      Tendsto (fun n ↦ |(∫ A,(F n A i:ℝ) ∂τ n)-(q i:ℝ)|) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [poisson_unfoldedRingWindowMean_uniform hδ hδ' hc hC hA hLower
      hUpper W L hW hL hN hScale hR.le hε] with n hn
    have hSub : B i⊆closedBall (0:ℂ) R := (subset_iUnion B i).trans (hUR.trans ball_subset_closedBall)
    rw [Real.dist_eq,sub_zero,abs_abs]
    exact hn (z n) (hz n) (B i) (hBm i) hSub
  obtain ⟨hDiskMean,hDiskMultiple⟩ := poisson_pathDiskMoments_tendsto hδ hδ' hc hC hD hOpen hHits
    W L z s P hz hs hsTop hsN hW₀ hL₀ hN hScale hSizes hR
  have hMean : Tendsto (fun n ↦ ∑ l,(m n l)^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ hDiskMean
    intro n
    apply Finset.sum_le_sum
    intro l _
    exact pow_le_pow_left₀ (integral_nonneg (fun _ ↦ Nat.cast_nonneg _))
      (integral_scaledBandWindowCount_le_expectedOpenUnfoldedDiskCount (s n) (z n) hU hUR) 2
  have hMultiple : Tendsto (fun n ↦ ∑ l,e n l) atTop (𝓝 0) := by
    have he₀ (n : ℕ) (l : (P n).Leaf) : 0≤e n l := by
      unfold e
      apply integral_nonneg
      intro A
      change 0≤multipleHitCount (scaledBandWindowCount (s n) (z n) U A:ℝ)
      unfold multipleHitCount
      exact ite_nonneg (Nat.cast_nonneg _) le_rfl
    apply squeeze_zero (fun n ↦ Finset.sum_nonneg fun l _ ↦ he₀ n l) ?_ hDiskMultiple
    intro n
    exact Finset.sum_le_sum (fun l _ ↦
      integral_scaledBandWindowMultipleHit_le_expectedOpenDiskMultipleHit (hs n) (z n) hU hUR)
  have hGapSum : Tendsto (fun n ↦ ∑ i,d n i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ hd i)
  have hRateSum : Tendsto (fun n ↦ ∑ i,|(∫ A,(F n A i:ℝ) ∂τ n)-(q i:ℝ)|) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ hm i)
  have hErr := (((hGapSum.const_mul (2:ℝ)).add hMean).add (hMultiple.const_mul (2:ℝ))).add hRateSum
  simp only [mul_zero,add_zero] at hErr
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp hErr).2 ε hε] with n hn S
  rw [dist_comm,Real.dist_eq]
  exact ((P n).abs_ringWindowCountLaw_sub_targetPoisson_le_of_moments
    (W n) (s n) (z n) hBm hDis q S).trans_lt hn

/-- Independent Poisson count laws for disjoint bounded Borel windows,
uniformly over the bulk centers and count events. -/
def BulkPoissonDisjointWindowCountLimit (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    ∀ (k : ℕ) (B : Fin k→Set ℂ),
      (∀ i,MeasurableSet (B i)) → (∀ i,Bornology.IsBounded (B i)) →
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
      TendstoUniformlyOn (fun n (p : ℂ×Set (Fin k→ℕ)) ↦
        (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
          (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) p.1)) p.1 B).real p.2)
        (fun p ↦ (planarPoissonWindowCountVectorLaw B).real p.2) atTop (bulk δ×ˢuniv)

theorem bulkPoissonDisjointWindowCountLimit_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkPoissonDisjointWindowCountLimit bulkMeanDensityLimit := by
  intro δ hδ hδ' W L hW hL hN hScale k B hBm hBb hDis
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  have hK : (bulk δ).Nonempty := ⟨0,by
    change ‖(0:ℂ)‖^2≤1-δ
    simpa using sub_nonneg.mpr hδ'.le⟩
  refine tendstoUniformlyOn_events_of_all_centers
    (A:=fun n w (S : Set (Fin k→ℕ)) ↦
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) w)) w B).real S)
    (u:=fun S ↦ (planarPoissonWindowCountVectorLaw B).real S) hK ?_
  intro z hz
  exact tendstoUniformly_disjointWindowCountVectorLaw_of_bulkLower hδ hδ' hc
    (fun w hw ↦ hν w (Nat.succ_le_iff.mpr hw)) W L z hz hW hL hN hScale B hBm hBb hDis

end NHBandPoisson
