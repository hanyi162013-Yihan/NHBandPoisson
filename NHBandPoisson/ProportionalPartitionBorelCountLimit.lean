module

public import NHBandPoisson.ProportionalPartitionCountReadout

/-! The original jointly coupled parent and subpath count vectors
converge in total variation, for all bounded Borel observation sets. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric Function
open scoped Topology BigOperators ENNReal

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I J : Type*} [Fintype I] [Fintype J] {W L : ℕ}

theorem abs_ringOpenPartitionWindowCounts_sub_leafSum_le
    (P : OpenPathPartition L) (e : I ≃ P.Leaf) (s : ℝ) (z : ℂ) (B : J → Set ℂ)
    (hB : ∀ j,MeasurableSet (B j)) (S : Set (Option (Option I) → J → ℕ)) :
    |((ringOpenPartitionJointLaw (W:=W) P e s z : Measure (Option (Option I)→PlanarVagueMeasure)).map
      (familyWindowCountVector B)).real S-
      ((Measure.pi (fun i ↦ scaledBandWindowCountVectorLaw
        (openMatrixLaw W (P.leafLength (e i))) s z B)).map withSummedParentCounts).real S|≤
      ringPartitionWindowDisagreement (W:=W) P s z B+cutPairWindowDisagreement W L s z B := by
  let μ := matrixLaw W L
  let Y := P.labeledLeafConfiguration (W:=W) e s z ∘ cutPeriodicWrap
  let X (A : BandMatrix W L) := withParentSpectrum (openCutConfiguration s z A)
    (ringPartitionConfiguration P e s z A)
  let F := familyWindowCountVector B ∘ X
  let Q := familyWindowCountVector B ∘ Y
  let G := withSummedParentCounts ∘ Q
  let D := {A : BandMatrix W L | ∃ j,scaledBandWindowCount s z (B j) A≠P.unfoldedRingLeafWindowCountVector s z B A j}
  let E := {A : BandMatrix W L | ∃ j,scaledBandWindowCount s z (B j) A≠scaledBandWindowCount s z (B j) (cutPeriodicWrap A)}
  have hX : Measurable X := measurable_withParentSpectrum (measurable_openCutConfiguration s z)
    (measurable_ringPartitionConfiguration P e s z)
  have hY : Measurable Y := measurable_ringLabeledLeafConfiguration P e s z
  have hF : Measurable F := (measurable_familyWindowCountVector B hB).comp hX
  have hQ : Measurable Q := (measurable_familyWindowCountVector B hB).comp hY
  have hG : Measurable G := measurable_withSummedParentCounts.comp hQ
  have hLeaf : μ.map Q=Measure.pi (fun i ↦ scaledBandWindowCountVectorLaw
      (openMatrixLaw W (P.leafLength (e i))) s z B) := by
    change μ.map (familyWindowCountVector B ∘ Y)=_
    rw [← Measure.map_map (measurable_familyWindowCountVector B hB) hY,
      P.map_ringLabeledLeafConfiguration e s z]
    change (Measure.pi (fun i ↦ (scaledBandSpectralPointProcessLaw
      (openMatrixLaw W (P.leafLength (e i))) s z : Measure PlanarVagueMeasure))).map
      (fun q i ↦ planarVagueWindowCountVector B (q i))=_
    rw [Measure.pi_map_pi (fun _ ↦ (measurable_planarVagueWindowCountVector B hB).aemeasurable)]
    simp only [map_scaledBandSpectralPointProcessLaw_planarVagueWindowCountVector _ _ _ B hB]
  have hGmap : μ.map G=(Measure.pi (fun i ↦ scaledBandWindowCountVectorLaw
      (openMatrixLaw W (P.leafLength (e i))) s z B)).map withSummedParentCounts := by
    change μ.map (withSummedParentCounts ∘ Q)=_
    rw [← Measure.map_map measurable_withSummedParentCounts hQ,hLeaf]
  have hGood (A : BandMatrix W L) (hA : A∉D∪E) : F A=G A := by
    funext k j
    have hD : scaledBandWindowCount s z (B j) A=P.unfoldedRingLeafWindowCountVector s z B A j := by
      by_contra h
      exact hA (Or.inl ⟨j,h⟩)
    have hE : scaledBandWindowCount s z (B j) A=scaledBandWindowCount s z (B j) (cutPeriodicWrap A) := by
      by_contra h
      exact hA (Or.inr ⟨j,h⟩)
    have hSum : sumCountVectors (Q A) j=P.unfoldedRingLeafWindowCountVector s z B A j :=
      P.sum_labeledLeafWindowCountVector_ring e s z B hB A j
    cases k with
    | none =>
      change planarVagueWindowCountVector B (openCutConfiguration s z A) j=sumCountVectors (Q A) j
      rw [openCutConfiguration,planarVagueWindowCountVector_ofFinite _ B hB j,hSum]
      exact hE.symm.trans hD
    | some k =>
      cases k with
      | none =>
        change planarVagueWindowCountVector B (ofFinite
          (fun l ↦ (s:ℂ)*(orderedEigenvalues A l-z))) j=sumCountVectors (Q A) j
        rw [planarVagueWindowCountVector_ofFinite _ B hB j,hSum]
        exact hD
      | some i => rfl
  change |((μ.map X).map (familyWindowCountVector B)).real S-_|≤_
  rw [Measure.map_map (measurable_familyWindowCountVector B hB) hX,← hGmap]
  exact (abs_measureReal_map_sub_le_of_agree_outside μ hF hG MeasurableSet.of_discrete hGood).trans
    (measureReal_union_le D E)

set_option maxHeartbeats 2300000 in
theorem tendstoUniformly_ringOpenPartitionBorelCounts
    (hOpen : BulkPoissonBorelWindowCountVariationLimit openMatrixLaw bulkMeanDensityLimit)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (P : ∀ n,OpenPathPartition (L n))
    (e : ∀ n,I ≃ (P n).Leaf) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hLeaf : ∀ n,(P n).minimumLength 4)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (p : I → Ioi (0:ℝ))
    (hP : ∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ)))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) {m : ℕ} {B : Fin m → Set ℂ}
    (hB : ∀ j,MeasurableSet (B j)) (hBb : ∀ j,Bornology.IsBounded (B j)) :
    TendstoUniformly (fun n S ↦
      (((ringOpenPartitionJointLaw (W:=W n) (P n) (e n)
        (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n) :
        Measure (Option (Option I)→PlanarVagueMeasure)).map (familyWindowCountVector B)).real S))
      (fun S ↦ ((proportionalRingOpenPartitionPoissonLaw p :
        Measure (Option (Option I)→PlanarVagueMeasure)).map (familyWindowCountVector B)).real S) atTop := by
  let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let A (n : ℕ) (i : I) :=
    scaledBandWindowCountVectorLaw (openMatrixLaw (W n) ((P n).leafLength (e n i))) (s n) (z n) B
  let Q (i : I) :=
    (proportionalPlanarPoissonLaw (p i) : Measure PlanarVagueMeasure).map (planarVagueWindowCountVector B)
  let : ∀ n i,IsProbabilityMeasure (A n i) := fun n i ↦
    isProbabilityMeasure_scaledBandWindowCountVectorLaw _ _ _ hB
  let : ∀ i,IsProbabilityMeasure (Q i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_planarVagueWindowCountVector B hB).aemeasurable).mpr
      inferInstance
  have hMean := (bulkGrowingWindowMeanUpper_ring_and_open_of_bulkLower hLower).2
  have hCounts (i : I) : TendstoUniformly (fun n S ↦ (A n i).real S) (fun S ↦ (Q i).real S) atTop :=
    tendstoUniformly_proportionalOpenBorelCounts hOpen hMean hδ hδ' W L (fun n ↦ (P n).leafLength (e n i))
      hW hL (fun n ↦ (P n).leafLength_ge_of_minimumLength (hLeaf n) (e n i))
      (fun n ↦ (Nat.le_add_left ..).trans ((P n).leafStart_add_leafLength_le (e n i)))
      hN hScale (p i) (hP i) z hz hB hBb
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  have hN₀ n : 0<((W n*L n:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_le_iff.mp (hW n)) ((by decide : 0<4).trans_le (hL n))
  have hν₀ n := hc.trans_le (hν _ (hW n) _ (hz n))
  have hs n : 0<s n := Real.sqrt_pos_of_pos (mul_pos (hN₀ n) (hν₀ n))
  have hsN n : c*((W n*L n:ℕ):ℝ)≤(s n)^2 := by
    unfold s
    rw [Real.sq_sqrt (mul_nonneg (hN₀ n).le (hν₀ n).le),mul_comm c]
    exact mul_le_mul_of_nonneg_left (hν _ (hW n) _ (hz n)) (hN₀ n).le
  have hRing := tendsto_ringPartitionWindowDisagreement_zero hLower hδ hδ' W L P e hW hL hN hScale
    p hP z hz hB hBb
  have hOpenCut := tendsto_cutPairWindowDisagreement_zero hδ hδ' hc W L s z hz hs hsN hW hL hN
    (singleCutBandwidthScale_of_poisson hN hScale) hB hBb
  have hErr := hRing.add hOpenCut
  rw [zero_add] at hErr
  rw [map_proportionalRingOpenPartitionPoissonLaw_familyWindowCountVector p B hB hBb]
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let η := ε/(4*((Fintype.card I:ℝ)+1))
  have hη : 0<η := by unfold η; positivity
  have hI : ∀ᶠ n in atTop,∀ i,∀ S,|(A n i).real S-(Q i).real S|≤η := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp (hCounts i) η hη] with n hn S
    have h := hn S
    rw [dist_comm,Real.dist_eq] at h
    exact h.le
  filter_upwards [hI,(tendsto_order.mp hErr).2 (ε/2) (by positivity)] with n hNear hSmall S
  rw [dist_comm,Real.dist_eq]
  let U := (Measure.pi (A n)).map withSummedParentCounts
  let V := (Measure.pi Q).map withSummedParentCounts
  let T := (ringOpenPartitionJointLaw (W:=W n) (P n) (e n) (s n) (z n) :
    Measure (Option (Option I)→PlanarVagueMeasure)).map (familyWindowCountVector B)
  change |T.real S-V.real S|<ε
  have hChange : |T.real S-U.real S|<ε/2 :=
    (abs_ringOpenPartitionWindowCounts_sub_leafSum_le (P n) (e n) (s n) (z n) B hB S).trans_lt hSmall
  have hModel : |U.real S-V.real S|≤∑ _ : I,η := by
    have hS : MeasurableSet S := MeasurableSet.of_discrete
    unfold U V
    rw [measureReal_def,measureReal_def,Measure.map_apply measurable_withSummedParentCounts hS,
      Measure.map_apply measurable_withSummedParentCounts hS]
    exact abs_pi_measureReal_sub_le_sum (A n) Q (fun _ ↦ η) (fun i T _ ↦ hNear i T)
      (measurable_withSummedParentCounts hS)
  have hSum : (∑ _ : I,η)≤ε/4 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold η
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hε]
  linarith only [abs_sub_le (T.real S) (U.real S) (V.real S),(hModel.trans hSum),hChange,hε]

universe u

def BulkProportionalRingOpenPartitionBorelCountLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ (p : I → Ioi (0:ℝ)),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ → ℂ),(∀ n,z n∈bulk δ) →
          ∀ (m : ℕ) (B : Fin m→Set ℂ),(∀ j,MeasurableSet (B j)) →
            (∀ j,Bornology.IsBounded (B j)) →
              TendstoUniformly (fun n S ↦
                ((ringOpenPartitionJointLaw (W:=W n) (P n) (e n)
                  (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n) :
                  Measure (Option (Option I)→PlanarVagueMeasure)).map (familyWindowCountVector B)).real S)
                (fun S ↦ ((proportionalRingOpenPartitionPoissonLaw p :
                  Measure (Option (Option I)→PlanarVagueMeasure)).map (familyWindowCountVector B)).real S) atTop

theorem bulkProportionalRingOpenPartitionBorelCountLimit_of_open_and_densityLower
    (hOpen : BulkPoissonBorelWindowCountVariationLimit openMatrixLaw bulkMeanDensityLimit)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkProportionalRingOpenPartitionBorelCountLimit.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hP z hz m B hB hBb
  exact tendstoUniformly_ringOpenPartitionBorelCounts hOpen hLower hδ hδ' W L P e
    hW hL hLeaf hN hScale p hP z hz hB hBb

end NHBandPoisson
