module

public import NHBandPoisson.SingleCutDiskGapRate
public import NHBandPoisson.SingleCutWindowTotalVariation
public import NHBandPoisson.PartitionWindowMomentPoissonError

/-! Quantitative comparison in total variation for counts in any
fixed finite family of unfolded disks. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology BigOperators

namespace NHBandPoisson

theorem abs_cutPair_scaledWindowCountVectorLaw_sub_le_expected {W L : ℕ}
    (s : ℝ) (z : ℂ) {I : Type*} [Fintype I] {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (S : Set (I→ℕ)) :
    |(scaledBandWindowCountVectorLaw (matrixLaw W L) s z B).real S-
      (scaledBandWindowCountVectorLaw (openMatrixLaw W L) s z B).real S|≤
      ∑ i,∫ A : BandMatrix W L,|(scaledBandWindowCount s z (B i) A:ℝ)-
        (scaledBandWindowCount s z (B i) (cutPeriodicWrap A):ℝ)| ∂matrixLaw W L := by
  let μ := matrixLaw W L
  let F (A : BandMatrix W L) := fun i ↦ scaledBandWindowCount s z (B i) A
  let Z := cutPeriodicWrap (W:=W) (ℓ:=L)
  let G := F ∘ Z
  have hF : Measurable F := measurable_scaledBandWindowCountVector s z hB
  have hZ : MeasurePreserving Z μ (openMatrixLaw W L) := measurePreserving_cutPeriodicWrap W L
  have hG : Measurable G := hF.comp hZ.measurable
  have hQ : (openMatrixLaw W L).map F=μ.map G := by
    rw [← hZ.map_eq,Measure.map_map hF hZ.measurable]
  have hFI (i : I) : Integrable (fun A ↦ (F A i:ℝ)) μ :=
    integrable_scaledBandWindowCount_real μ s z (hB i)
  have hGI (i : I) : Integrable (fun A ↦ (G A i:ℝ)) μ :=
    hZ.integrable_comp_of_integrable (integrable_scaledBandWindowCount_real _ s z (hB i))
  change |(μ.map F).real S-((openMatrixLaw W L).map F).real S|≤_
  rw [hQ]
  exact abs_measureReal_map_countVector_sub_le_sum μ hF hG (fun i ↦ ((hFI i).sub (hGI i)).abs)
    S.to_countable.measurableSet

/-- The rate of the single-cut comparison for a family of disks.
The disks can overlap and can vary with the matrix size. -/
def BulkCutPairDiskCountRate (I : Type*) [Fintype I] (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R → ∃ C>0,
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop → SingleCutBandwidthScale W L →
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ (u : I→ℂ) (r : I→ℝ),
        (∀ i,0≤r i) → (∀ i,‖u i‖+r i≤R) →
        ∀ S : Set (I→ℕ),
        let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)
        let B := fun i ↦ ball (u i) (r i)
        |(scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s z B).real S-
          (scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s z B).real S|≤
          C*singleCutBandwidthRatio (W n) (W n*L n)

set_option maxHeartbeats 1200000 in
theorem bulkCutPairDiskCountRate_of_bulkLower {I : Type*} [Fintype I] {ν : ℕ→ℂ→ℝ}
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤ν W z) :
    BulkCutPairDiskCountRate I ν := by
  intro δ R hδ hδ' hR
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  obtain ⟨A,hA,b,hb,hGap⟩ := exists_cutPair_unfoldedDiskGap_rate hδ hδ' (p:=1) zero_le_one hc hLower
  let C := 1+(Fintype.card I:ℝ)*(A*R^2+b)
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro W L hW hL hN hScale
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [hGap W L hW hL hN hScale R hR,hLog.eventually_ge_atTop 1] with n hn hLog₁ z hz u r hr hGeom S
  intro s B
  let N := W n*L n
  let β := singleCutBandwidthRatio (W n) N
  have hβ : 0≤β := by
    unfold β singleCutBandwidthRatio
    exact div_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans hLog₁)) (Nat.cast_nonneg _)
  let μ := matrixLaw (W n) (L n)
  let X (A' : BandMatrix (W n) (L n)) := fun j ↦ (s:ℂ)*(orderedEigenvalues A' j-z)
  let Y (A' : BandMatrix (W n) (L n)) := X (cutPeriodicWrap A')
  have hGap' (i : I) :
      (∫ A',|configurationDiskCount (X A') (u i) (r i)-
        configurationDiskCount (Y A') (u i) (r i)| ∂μ)≤(A*R^2+b)*β := by
    have he := hn z hz (u i) (r i) (hr i) (hGeom i)
    dsimp only at he
    rw [Real.rpow_neg_one] at he
    have hri : r i≤R := (le_add_of_nonneg_left (norm_nonneg _)).trans (hGeom i)
    have hR2 := pow_le_pow_left₀ (hr i) hri 2
    have hInv := inv_size_le_singleCutBandwidthRatio (hW n) hLog₁
    exact he.trans ((add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2 hA) hβ)
      (mul_le_mul_of_nonneg_left hInv hb.le)).trans_eq (by ring))
  have he := abs_cutPair_scaledWindowCountVectorLaw_sub_le_expected (W:=W n) (L:=L n) s z
    (B:=B) (fun _ ↦ measurableSet_ball) S
  simp_rw [scaledBandWindowCount_cast_eq_sum] at he
  refine he.trans ?_
  change (∑ i,∫ A',|configurationDiskCount (X A') (u i) (r i)-
    configurationDiskCount (Y A') (u i) (r i)| ∂μ)≤C*β
  calc
    _≤∑ _i : I,(A*R^2+b)*β := Finset.sum_le_sum fun i _ ↦ hGap' i
    _≤_ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      unfold C
      nlinarith only [hβ]

end NHBandPoisson
