module

public import NHBandPoisson.BorelWindowDilationArea
public import NHBandPoisson.SeparatedWholeSpectrumLimit

/-! The joint Borel count approximation remains valid with the
unfolding factor calculated separately at each moving center. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal symmDiff BigOperators

namespace NHBandPoisson

theorem scaledBandWindowCount_mul_scale {W L : ℕ} (r s : ℝ) (z : ℂ) (B : Set ℂ)
    (A : BandMatrix W L) :
    scaledBandWindowCount (r*s) z B A =
      scaledBandWindowCount s z ((fun w : ℂ ↦ r • w) ⁻¹' B) A := by
  classical
  unfold scaledBandWindowCount finitePointWindowCount
  congr 1
  apply Finset.filter_congr
  intro j _
  change (((r*s:ℝ):ℂ)*(orderedEigenvalues A j-z)∈B) ↔ (r • ((s:ℂ)*(orderedEigenvalues A j-z))∈B)
  rw [Complex.real_smul,Complex.ofReal_mul,mul_assoc]

def localUnfoldingCountVectorLaw {W L : ℕ} {I : Type*} (μ : Measure (BandMatrix W L))
    (s : I → ℝ) (z : I → ℂ) (B : I → Set ℂ) : Measure (I → ℕ) :=
  μ.map (fun A i ↦ scaledBandWindowCount (s i) (z i) (B i) A)

universe u

def BulkNaturallyUnfoldedBorelCountVariation (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ → ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (I : Type u) [Fintype I],∀ (B : I → Set ℂ),
        (∀ i,MeasurableSet (B i)) → (∀ i,Bornology.IsBounded (B i)) →
        ∀ (a : ℕ → I → ℂ) (R : ℕ → ℝ),(∀ n,0≤R n) → (∀ n i,‖a n i‖≤R n) →
          Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) →
          ∀ z : ℕ → ℂ,(∀ n,z n∈bulk δ) →
            ∀ ε>0,∀ᶠ n in atTop,∀ S : Set (I → ℕ),
              let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
              let v (i : I) := z n+a n i/(s:ℂ)
              let t (i : I) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v i))
              |(localUnfoldingCountVectorLaw (μ (W n) (L n)) t v B).real S-
                (PlanarPoissonSample.borelWindowCountVectorLaw
                  (fun i ↦ translatedWindow (a n i) (B i))).real S|≤ε

set_option maxHeartbeats 2400000 in
theorem bulkNaturallyUnfoldedBorelCountVariation_of_common_and_mean
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hCommon : BulkTranslatedBorelWindowCountVariation.{u} μ)
    (hMean : BulkGrowingWindowMeanUpper μ)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkNaturallyUnfoldedBorelCountVariation.{u} μ := by
  intro δ hδ hδ' W L hW hL hN hScale I _ B hB hBb a R hR hBounds hGrowth z hz ε hε
  obtain ⟨K,hK,hKSub⟩ := (Bornology.isBounded_iUnion.mpr hBb).subset_ball_lt 0 (0:ℂ)
  have hBK (i : I) : B i⊆closedBall (0:ℂ) K := (subset_iUnion _ i).trans (hKSub.trans ball_subset_closedBall)
  obtain ⟨c,hc,hCν⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,b,hb,hMean⟩ := hMean δ hδ hδ' W L hW hL hN hScale
  let N (n : ℕ) : ℝ := ((W n*L n:ℕ):ℝ)
  let ν n := bulkMeanDensityLimit (W n) (z n)
  let s n := Real.sqrt (N n*ν n)
  let v (n : ℕ) (i : I) := z n+a n i/(s n:ℂ)
  let t (n : ℕ) (i : I) := Real.sqrt (N n*bulkMeanDensityLimit (W n) (v n i))
  let r (n : ℕ) (i : I) := Real.sqrt (bulkMeanDensityLimit (W n) (v n i)/ν n)
  have hs n : s n≠0 := (Real.sqrt_pos_of_pos (mul_pos (by
    change 0<((W n*L n:ℕ):ℝ)
    exact_mod_cast (Nat.mul_pos (Nat.succ_le_iff.mp (hW n)) ((by decide : 0<4).trans_le (hL n))))
    (hc.trans_le (hCν _ (hW n) _ (hz n))))).ne'
  have hFactors (i : I) := tendsto_bulkUnfoldingRatio_of_growingWindow hLower hδ hδ' W L hW hL hN
    (fun n ↦ 2*R n+1) (fun n ↦ by linarith only [hR n]) hGrowth z (fun n ↦ a n i) hz
    (fun n ↦ by linarith only [hR n,hBounds n i])
  have hRHalf : ∀ᶠ n in atTop,∀ i,1/2<r n i := Filter.eventually_all.mpr fun i ↦
    (tendsto_order.mp (hFactors i).1).1 (1/2) (by norm_num)
  let D n i := (fun w : ℂ ↦ r n i • w) ⁻¹' (B i)
  let U n i := translatedWindow (a n i) (B i)
  let V n i := translatedWindow (a n i) (D n i)
  let E n := ⋃ i,V n i∆U n i
  have hD n i : MeasurableSet (D n i) := (measurable_const_smul (r n i)) (hB i)
  have hU n i : MeasurableSet (U n i) := measurableSet_translatedWindow _ (hB i)
  have hV n i : MeasurableSet (V n i) := measurableSet_translatedWindow _ (hD n i)
  have hE n : MeasurableSet (E n) := MeasurableSet.iUnion fun i ↦ (hV n i).symmDiff (hU n i)
  have hVol (i : I) : Tendsto (fun n ↦ volume.real (V n i∆U n i)) atTop (𝓝 0) := by
    have he n : volume.real (V n i∆U n i)=volume.real (D n i∆B i) := by
      change volume.real (translatedWindow (a n i) (D n i)∆translatedWindow (a n i) (B i))=_
      rw [← translatedWindow_symmDiff,measureReal_def,measureReal_def,
        volume_translatedWindow _ ((hD n i).symmDiff (hB i))]
    simp_rw [he]
    exact tendsto_volumeReal_smul_preimage_symmDiff (hFactors i).1 (hB i) (hBb i)
  have hErr : Tendsto (fun n ↦ C*volume.real (E n)) atTop (𝓝 0) := by
    have hSum := tendsto_finsetSum Finset.univ (fun i _ ↦ hVol i)
    simp only [Finset.sum_const_zero] at hSum
    have h := squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_iUnion_fintype_le (fun i ↦ V n i∆U n i)) hSum
    simpa only [mul_zero] using h.const_mul C
  let R' n := 2*R n+1+2*K
  have hR' n : 0<R' n := by unfold R'; linarith only [hR n,hK]
  have hA' n i : K+‖a n i‖≤R' n := by unfold R'; linarith only [hR n,hK,hBounds n i]
  have hRG : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R' n+1)) atTop (𝓝 0) := by
    have he n : R' n+1=(2*R n+1)+(2*K+1) := by unfold R'; ring
    simp_rw [he]
    exact tendsto_poissonObservationErrorScale_add_const W (fun n ↦ W n*L n) (fun n ↦ 2*R n+1)
      (fun n ↦ by linarith only [hR n]) hGrowth (by linarith)
  have hVar := hCommon δ hδ hδ' W L hW hL hN hScale I B K hB hBK a R' hR' hA' hRG
    (ε/2) (by positivity)
  filter_upwards [hVar,hMean,hRHalf,(tendsto_order.mp hRG).2 b hb,(tendsto_order.mp hErr).2 (ε/2) (by positivity)]
    with n hTV hMeanN hrN hSmall hErrN
  intro S st vt tt
  let M := μ (W n) (L n)
  have hBd : E n⊆closedBall (0:ℂ) (R' n) := iUnion_subset fun i ↦ symmDiff_subset_union.trans
    (union_subset (translatedWindow_subset_closedBall (smul_preimage_subset_closedBall (hrN i).le (hBK i))
      (by unfold R'; linarith only [hR n,hBounds n i]))
      (translatedWindow_subset_closedBall (hBK i) (hA' n i)))
  have hLaw : localUnfoldingCountVectorLaw M (t n) (v n) B=
      scaledBandWindowCountVectorLaw M (s n) (z n) (V n) := by
    unfold localUnfoldingCountVectorLaw scaledBandWindowCountVectorLaw
    congr 1
    funext A i
    rw [show t n i=r n i*s n from ((hFactors i).2 n).symm,scaledBandWindowCount_mul_scale,
      scaledBandWindowCount_translatedWindow (hs n)]
  have hSub : ∀ i,V n i∆U n i⊆E n := fun i ↦ subset_iUnion (fun j ↦ V n j∆U n j) i
  have hCmp := abs_scaledBandWindowCountVectorLaw_sub_le_mean M (s n) (z n) (hV n) (hU n) (hE n) hSub S
  have hMeanE := hMeanN (R' n) (hR' n) hSmall.le (z n) (hz n) (E n) (hE n) hBd
  let P := scaledBandWindowCountVectorLaw M (s n) (z n) (U n)
  change |(localUnfoldingCountVectorLaw M (t n) (v n) B).real S-
    (PlanarPoissonSample.borelWindowCountVectorLaw (U n)).real S|≤ε
  rw [hLaw]
  have hChange : |(scaledBandWindowCountVectorLaw M (s n) (z n) (V n)).real S-P.real S|≤
      C*volume.real (E n) := hCmp.trans hMeanE
  have hModel : |P.real S-(PlanarPoissonSample.borelWindowCountVectorLaw (U n)).real S|≤ε/2 :=
    hTV (z n) (hz n) S
  exact (abs_sub_le _ (P.real S) _).trans ((add_le_add hChange hModel).trans (by linarith only [hErrN]))

theorem eventually_naturallyUnfoldedProductPoissonCounts
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)}
    (hVar : BulkNaturallyUnfoldedBorelCountVariation.{u} μ)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {I : Type u} [Fintype I] {B : I → Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (a : ℕ → I → ℂ) (R : ℕ → ℝ) (hR : ∀ n,0≤R n) (hA : ∀ n i,‖a n i‖≤R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0))
    (hDis : ∀ᶠ n in atTop,∀ i j,i≠j →
      volume (translatedWindow (a n i) (B i)∩translatedWindow (a n j) (B j))=0)
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ S : Set (I → ℕ),
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      let v (i : I) := z n+a n i/(s:ℂ)
      let t (i : I) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v i))
      |(localUnfoldingCountVectorLaw (μ (W n) (L n)) t v B).real S-
        (planarPoissonWindowCountVectorLaw B).real S|≤ε := by
  filter_upwards [hVar δ hδ hδ' W L hW hL hN hScale I B hB hBb a R hR hA hGrowth z hz ε hε,hDis]
    with n hTV hDisN S s v t
  let U (i : I) := translatedWindow (a n i) (B i)
  have hU i : MeasurableSet (U i) := measurableSet_translatedWindow _ (hB i)
  have hUb i : Bornology.IsBounded (U i) := by
    obtain ⟨K,_,hK⟩ := (hBb i).subset_ball_lt 0 (0:ℂ)
    exact isBounded_closedBall.subset
      (translatedWindow_subset_closedBall (hK.trans ball_subset_closedBall) (le_refl (K+‖a n i‖)))
  have hEq := (PlanarPoissonSample.borelWindowCountVectorLaw_eq_product hU hUb hDisN).trans
    (planarPoissonWindowCountVectorLaw_translatedWindow B hB (a n))
  simpa only [← hEq] using hTV S

end NHBandPoisson
