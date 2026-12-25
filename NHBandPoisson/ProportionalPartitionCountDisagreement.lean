module

public import NHBandPoisson.ProportionalPartitionBorelAgreement
public import NHBandPoisson.SingleCutWindowAgreement

/-! Under the original matrix coupling, all counts in a fixed finite
Borel window family agree with their cut-and-superpose counterparts. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace NHBandPoisson

variable {W L : ℕ}

def ringPartitionWindowDisagreement {J : Type*} [Fintype J] (P : OpenPathPartition L)
    (s : ℝ) (z : ℂ) (B : J → Set ℂ) : ℝ :=
  (matrixLaw W L).real {A | ∃ i,scaledBandWindowCount s z (B i) A≠
    P.unfoldedRingLeafWindowCountVector s z B A i}

theorem tendsto_ringPartitionWindowDisagreement_zero
    {I : Type*} [Fintype I]
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (P : ∀ n,OpenPathPartition (L n))
    (e : ∀ n,I ≃ (P n).Leaf) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (p : I → Ioi (0:ℝ))
    (hP : ∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ)))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) {J : Type*} [Fintype J] {B : J → Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) :
    Tendsto (fun n ↦ ringPartitionWindowDisagreement (W:=W n) (P n)
      (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n) B) atTop (𝓝 0) := by
  let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let μ n := matrixLaw (W n) (L n)
  let X (n : ℕ) (i : J) (A : BandMatrix (W n) (L n)) := scaledBandWindowCount (s n) (z n) (B i) A
  let Y (n : ℕ) (i : J) (A : BandMatrix (W n) (L n)) :=
    (P n).unfoldedRingLeafWindowCountVector (s n) (z n) B A i
  let d (n : ℕ) (i : J) := ∫ A,|(X n i A:ℝ)-(Y n i A:ℝ)| ∂μ n
  have hD i : Tendsto (fun n ↦ d n i) atTop (𝓝 0) :=
    tendsto_integral_abs_ringPartitionBorelCountDifference hLower hδ hδ' W L P e hW hL hN hScale
      p hP z hz (hB i) (hBb i)
  have hSum : Tendsto (fun n ↦ ∑ i,d n i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ hD i)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hSum
  apply Eventually.of_forall
  intro n
  have he : {A | ∃ i,X n i A≠Y n i A}=⋃ i,{A | X n i A≠Y n i A} := by
    ext A
    simp only [mem_ofPred_eq,mem_iUnion]
  change (μ n).real {A | ∃ i,X n i A≠Y n i A}≤_
  rw [he]
  refine (measureReal_iUnion_fintype_le (μ:=μ n) (fun i ↦ {A | X n i A≠Y n i A})).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have hx : Measurable (X n i) := measurable_scaledBandWindowCount _ _ (hB i)
  have hy : Measurable (Y n i) := (measurable_pi_apply i).comp
    ((P n).measurable_unfoldedRingLeafWindowCountVector (W n) (s n) (z n) hB)
  have hIx : Integrable (fun A ↦ (X n i A:ℝ)) (μ n) :=
    integrable_scaledBandWindowCount_real (μ n) (s n) (z n) (hB i)
  have hIy : Integrable (fun A ↦ (Y n i A:ℝ)) (μ n) :=
    (P n).integrable_unfoldedRingLeafWindowCountVector_real (W n) (s n) (z n) hB i
  exact measureReal_natDisagreement_le_integral_abs (μ n) hx hy (hIx.sub hIy).abs

end NHBandPoisson
