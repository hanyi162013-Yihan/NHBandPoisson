module

public import NHBandPoisson.RegularTranslatedWindowCounts

/-! An unfolded area bound removes the frontier assumption for
moving translates of fixed bounded Borel windows. Area-disjoint
translates then have a product Poisson approximation. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators symmDiff

namespace NHBandPoisson

theorem exists_compact_areaNullFrontier_symmDiff_closedBall_lt
    {B : Set ℂ} {K : ℝ} (hB : MeasurableSet B) (hBK : B ⊆ closedBall (0:ℂ) K)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ D, IsCompact D ∧ volume (frontier D)=0 ∧
      D ⊆ closedBall (0:ℂ) K ∧ volume (B∆D)<ε := by
  let Q := closedBall (0:ℂ) K
  have hF : (volume : Measure ℂ) B ≠ ∞ :=
    measure_ne_top_of_subset hBK (isCompact_closedBall _ _).measure_lt_top.ne
  obtain ⟨C,hC,hNull,_,hError⟩ := exists_compact_areaNullFrontier_symmDiff_lt hB hF
    isOpen_univ (subset_univ B) hε
  refine ⟨C∩Q,hC.inter_right isClosed_closedBall,?_,inter_subset_right,
    (measure_mono ?_).trans_lt hError⟩
  · have hQ : volume (frontier Q)=0 :=
      measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume (0:ℂ) K)
    refine measure_mono_null ((frontier_inter_subset C Q).trans ?_) (measure_union_null hNull hQ)
    exact union_subset_union inter_subset_left inter_subset_right
  · intro z hz
    rcases mem_symmDiff.mp hz with hz | hz
    · exact mem_symmDiff.mpr (Or.inl ⟨hz.1,fun h ↦ hz.2 ⟨h,hBK hz.1⟩⟩)
    · exact mem_symmDiff.mpr (Or.inr ⟨hz.1.1,hz.2⟩)

theorem translatedWindow_symmDiff (a : ℂ) (B D : Set ℂ) :
    translatedWindow a (B∆D) = translatedWindow a B ∆ translatedWindow a D := by
  simp only [translatedWindow_eq_preimage,preimage_symmDiff]

theorem exists_compact_windowFamily_uniform_translatedApproximation
    {I : Type*} [Fintype I] {B : I → Set ℂ} {K η : ℝ}
    (hB : ∀ i,MeasurableSet (B i)) (hBK : ∀ i,B i⊆closedBall (0:ℂ) K) (hη : 0<η) :
    ∃ D : I → Set ℂ,(∀ i,IsCompact (D i)) ∧ (∀ i,volume (frontier (D i))=0) ∧
      (∀ i,D i⊆closedBall (0:ℂ) K) ∧
      ∀ a : I → ℂ,volume.real (⋃ i,translatedWindow (a i) (B i) ∆ translatedWindow (a i) (D i)) ≤ η := by
  classical
  let m : ℝ := Fintype.card I
  let t := η/(m+1)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have ht : 0 < t := by unfold t; positivity
  have hApprox (i : I) := exists_compact_areaNullFrontier_symmDiff_closedBall_lt (hB i) (hBK i)
    (ENNReal.ofReal_ne_zero_iff.mpr ht)
  choose D hD hNull hDK hErr using hApprox
  have hDm (i : I) := (hD i).measurableSet

  refine ⟨D,hD,hNull,hDK,fun a ↦ ?_⟩
  apply (measureReal_iUnion_fintype_le (fun i ↦ translatedWindow (a i) (B i) ∆ translatedWindow (a i) (D i))).trans
  calc
    _ ≤ ∑ _i : I,t := by
      apply Finset.sum_le_sum
      intro i _
      rw [show translatedWindow (a i) (B i) ∆ translatedWindow (a i) (D i) = translatedWindow (a i) (B i ∆ D i) from
        (translatedWindow_symmDiff _ _ _).symm,measureReal_def,
        volume_translatedWindow _ ((hB i).symmDiff (hDm i))]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hErr i).le).trans_eq
        (ENNReal.toReal_ofReal ht.le)
    _ = m*t := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ η := by
      unfold t
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<m+1)]
      nlinarith only [hη.le]

universe u

def BulkTranslatedBorelWindowCountVariation (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ → ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (I : Type u) [Fintype I],∀ (B : I → Set ℂ) (K : ℝ),
        (∀ i,MeasurableSet (B i)) → (∀ i,B i⊆closedBall (0:ℂ) K) →
        ∀ (a : ℕ → I → ℂ) (R : ℕ → ℝ),(∀ n,0<R n) →
          (∀ n i,K+‖a n i‖≤R n) →
          Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n+1)) atTop (𝓝 0) →
          ∀ ε>0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ S : Set (I → ℕ),
            let U (i : I) := translatedWindow (a n i) (B i)
            let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
            |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z U).real S-
              (PlanarPoissonSample.borelWindowCountVectorLaw U).real S|≤ε

theorem bulkTranslatedBorelWindowCountVariation_of_regular_and_mean
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hRegular : BulkRegularTranslatedWindowCountVariation.{u} μ)
    (hMean : BulkGrowingWindowMeanUpper μ) : BulkTranslatedBorelWindowCountVariation.{u} μ := by
  classical
  intro δ hδ hδ' W L hW hL hN hScale I _ B K hB hBK a R hR hBounds hGrowth ε hε
  obtain ⟨C,hC,b,hb,hMean⟩ := hMean δ hδ hδ' W L hW hL hN hScale
  let η := ε/(4*(C+1))
  have hη : 0<η := by unfold η; positivity
  obtain ⟨D,hD,hNull,hDK,hErr⟩ := exists_compact_windowFamily_uniform_translatedApproximation hB hBK hη
  have hDm (i : I) := (hD i).measurableSet
  let U n i := translatedWindow (a n i) (B i)
  let V n i := translatedWindow (a n i) (D i)
  let E n := ⋃ i,U n i ∆ V n i
  have hU n i := measurableSet_translatedWindow (a n i) (hB i)
  have hV n i := measurableSet_translatedWindow (a n i) (hDm i)
  have hE n : MeasurableSet (E n) := MeasurableSet.iUnion fun i ↦ (hU n i).symmDiff (hV n i)
  have hER n : E n ⊆ closedBall (0:ℂ) (R n) := iUnion_subset fun i ↦ symmDiff_subset_union.trans
    (union_subset (translatedWindow_subset_closedBall (hBK i) (hBounds n i))
      (translatedWindow_subset_closedBall (hDK i) (hBounds n i)))
  have hArea n : volume.real (E n) ≤ η := hErr (a n)
  have hApproxLaw := hRegular δ hδ hδ' W L hW hL hN hScale I D K hDm hDK hNull a R hR hBounds
    hGrowth (ε/2) (by positivity)
  have hηMul : (C+1)*η=ε/4 := by
    unfold η
    field_simp
  filter_upwards [hApproxLaw,hMean,(tendsto_order.mp hGrowth).2 b hb] with n hn hM hSmall
  intro z hz S U' s
  let A := scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z (U n)
  let D' := scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z (V n)
  let P := PlanarPoissonSample.borelWindowCountVectorLaw (U n)
  let Q := PlanarPoissonSample.borelWindowCountVectorLaw (V n)
  have hIn (i : I) : U n i∆V n i ⊆ E n := subset_iUnion (fun j ↦ U n j∆V n j) i
  have hAD : |A.real S-D'.real S| ≤ C*volume.real (E n) :=
    (abs_scaledBandWindowCountVectorLaw_sub_le_mean _ s z (hU n) (hV n) (hE n) hIn S).trans
      (hM (R n) (hR n) hSmall.le z hz (E n) (hE n) (hER n))
  have hPQ : |P.real S-Q.real S| ≤ volume.real (E n) :=
    PlanarPoissonSample.abs_borelWindowCountVectorLaw_sub_le_area (hU n) (hV n) (hE n)
      (isBounded_closedBall.subset (hER n)) hIn S
  have hDQ : |D'.real S-Q.real S| ≤ ε/2 := hn z hz S
  have hTP : C*volume.real (E n)+volume.real (E n) ≤ ε/4 := by
    rw [← add_one_mul,← hηMul]
    exact mul_le_mul_of_nonneg_left (hArea n) (by positivity)
  change |A.real S-P.real S| ≤ ε
  calc
    _ ≤ |A.real S-D'.real S|+(|D'.real S-Q.real S|+|Q.real S-P.real S|) := by
      simpa only [Real.dist_eq] using ((dist_triangle (A.real S) (D'.real S) (P.real S)).trans
        (add_le_add le_rfl (dist_triangle (D'.real S) (Q.real S) (P.real S))))
    _ ≤ C*volume.real (E n)+(ε/2+volume.real (E n)) :=
      add_le_add hAD (add_le_add hDQ (by simpa only [abs_sub_comm] using hPQ))
    _ ≤ ε := by linarith only [hTP,hε]

theorem eventually_productPoissonTranslatedWindowCountApproximation
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} (hLimit : BulkTranslatedBorelWindowCountVariation.{u} μ)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {I : Type u} [Fintype I] {B : I → Set ℂ} {K : ℝ}
    (hB : ∀ i,MeasurableSet (B i)) (hBK : ∀ i,B i⊆closedBall (0:ℂ) K)
    (a : ℕ → I → ℂ) (R : ℕ → ℝ) (hR : ∀ n,0<R n) (hBounds : ∀ n i,K+‖a n i‖≤R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n+1)) atTop (𝓝 0))
    (hDis : ∀ᶠ n in atTop,∀ i j,i≠j → volume (translatedWindow (a n i) (B i)∩translatedWindow (a n j) (B j))=0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ S : Set (I → ℕ),
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z
        (fun i ↦ translatedWindow (a n i) (B i))).real S-(planarPoissonWindowCountVectorLaw B).real S|≤ε := by
  let U n i := translatedWindow (a n i) (B i)
  have hU n i : MeasurableSet (U n i) := measurableSet_translatedWindow _ (hB i)
  have hUb n i : Bornology.IsBounded (U n i) :=
    isBounded_closedBall.subset (translatedWindow_subset_closedBall (hBK i) (hBounds n i))
  filter_upwards [hLimit δ hδ hδ' W L hW hL hN hScale I B K hB hBK a R hR hBounds hGrowth ε hε,hDis]
    with n hn hDisN
  intro z hz S s
  have hTarget : PlanarPoissonSample.borelWindowCountVectorLaw (U n) =
      planarPoissonWindowCountVectorLaw B :=
    (PlanarPoissonSample.borelWindowCountVectorLaw_eq_product (hU n) (hUb n) hDisN).trans
      (planarPoissonWindowCountVectorLaw_translatedWindow B hB (a n))
  rw [← hTarget]
  exact hn z hz S

end NHBandPoisson
