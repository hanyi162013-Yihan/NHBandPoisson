module

public import NHBandPoisson.PhysicalLocationWholeRectangleCoupling

/-! Location rectangles can be clipped to a bounded open interval
containing every normalized block location. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal symmDiff

namespace NHBandPoisson

theorem measure_wholeOrientedObservation_apply_eq_zero_of_avoid {I : Type*} [Fintype I]
    (x : I→OrientedBarycenterPoint) {D : Set OrientedBarycenterPoint}
    (hD : MeasurableSet D) (hAvoid : ∀ i,x i∉D) :
    (wholeOrientedObservation x).measure D=0 := by
  change (∑ i,Measure.dirac (x i)) D=0
  rw [Measure.finsetSum_apply]
  exact Finset.sum_eq_zero (fun i _ ↦ by rw [Measure.dirac_apply' _ hD,indicator_of_notMem (hAvoid i)])

theorem markedVagueCount_orientedSpectralWindow_inter_eq_of_location_support
    (p : MarkedVagueSpectrum) (b : Bool) (B : Set ℂ) (T U : Set ℝ)
    (hSupport : p.measure ((fun q : OrientedBarycenterPoint ↦ q.2.2) ⁻¹' Uᶜ)=0) :
    markedVagueCount (orientedSpectralWindow b B (T∩U)) p=markedVagueCount (orientedSpectralWindow b B T) p := by
  have hSub : orientedSpectralWindow b B (T∩U)∆orientedSpectralWindow b B T⊆
      (fun q : OrientedBarycenterPoint ↦ q.2.2) ⁻¹' Uᶜ := by
    intro q hq
    simp only [orientedSpectralWindow,barycenterRectangle,Set.mem_symmDiff,Set.mem_sdiff,mem_prod,mem_inter_iff,
      mem_preimage,mem_compl_iff] at hq ⊢
    tauto
  have hEq := measure_congr (measure_symmDiff_eq_zero_iff.mp (measure_mono_null hSub hSupport))
  unfold markedVagueCount
  simp_rw [measureReal_def,hEq]

theorem real_periodicLocationObservation_location_compl_null {W L : ℕ}
    (maximizer : Bool) (s : ℝ) (z : ℂ) (A : BandMatrix W L) {U : Set ℝ}
    (hU : MeasurableSet U) (hIn : Icc (0:ℝ) 1⊆U) :
    (periodicLocationObservation maximizer s z A).measure
      ((fun q : OrientedBarycenterPoint ↦ q.2.2) ⁻¹' Uᶜ)=0 := by
  have hMeas : MeasurableSet ((fun q : OrientedBarycenterPoint ↦ q.2.2) ⁻¹' Uᶜ) :=
    (measurable_snd.comp measurable_snd) hU.compl
  cases maximizer
  · exact measure_wholeOrientedObservation_apply_eq_zero_of_avoid (periodicBarycenterAtoms s z A) hMeas
      (fun i hi ↦ hi (hIn (periodicBarycenterAtoms_mark_mem_unitInterval s z A i)))
  · exact measure_wholeOrientedObservation_apply_eq_zero_of_avoid (periodicMaximizerAtoms s z A) hMeas
      (fun i hi ↦ hi (hIn (periodicMaximizerAtoms_mark_mem_unitInterval s z A i)))

namespace MarkedPoissonSample

theorem ae_location_compl_null {U : Set ℝ} (hU : MeasurableSet U) (hIn : Icc (0:ℝ) 1⊆U) :
    ∀ᵐ x ∂law,(configuration x).measure ((fun q : OrientedBarycenterPoint ↦ q.2.2) ⁻¹' Uᶜ)=0 := by
  let C := (fun q : OrientedBarycenterPoint ↦ q.2.2) ⁻¹' Uᶜ
  have hC : MeasurableSet C := (measurable_snd.comp measurable_snd) hU.compl
  filter_upwards [ae_marks_mem_unitInterval] with x hx
  change (atoms x) C=0
  rw [atoms,Measure.sum_apply _ hC]
  have hZero m : (MarkedPoissonAnnulus.configuration m (x m)).measure C=0 :=
    measure_wholeOrientedObservation_apply_eq_zero_of_avoid (MarkedPoissonAnnulus.activeAtoms (x m)) hC
      (fun i hi ↦ hi (hIn (hx m i.2.val)))
  simp_rw [hZero,tsum_zero]

end MarkedPoissonSample

theorem uniformBlockLocationLaw_frontier_inter_location_null {T U : Set ℝ}
    (hT : uniformBlockLocationLaw (frontier T)=0) (hU : IsOpen U) (hIn : Icc (0:ℝ) 1⊆U) :
    uniformBlockLocationLaw (frontier (T∩U))=0 := by
  have hNull : uniformBlockLocationLaw (frontier U)=0 := by
    rw [uniformBlockLocationLaw,Measure.restrict_apply isClosed_frontier.measurableSet]
    have he : frontier U∩Icc (0:ℝ) 1=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hMem : t∈interior U := by rw [hU.interior_eq]; exact hIn ht.2
      exact ht.1.2 hMem
    rw [he,measure_empty]
  apply measure_mono_null (frontier_inter_subset _ _)
  exact measure_union_null (measure_mono_null inter_subset_left hT) (measure_mono_null inter_subset_right hNull)

def BulkPeriodicWholeLocationRectangleCoupling : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ (b : ℕ→Bool) (B : ℕ→Set ℂ) (T : ℕ→Set ℝ),
        (∀ i,MeasurableSet (B i)) → (∀ i,Bornology.IsBounded (B i)) →
        (∀ i,MeasurableSet (T i)) → (∀ i,uniformBlockLocationLaw (frontier (T i))=0) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let D i := orientedSpectralWindow (b i) (B i) (T i)
          ∃ P : Measure (WholeLocationCouplingSpace W L),
            P.map (fun p ↦ p.1.1)=MarkedPoissonSample.law ∧
              (∀ n,P.map (fun p ↦ p.2 n)=matrixLaw (W n) (L n)) ∧
              ∀ᵐ p ∂P,Tendsto (fun n ↦ periodicLocationPair (s n) (z n) (p.2 n))
                atTop (𝓝 (markedPoissonLocationPair p.1.1)) ∧
                ∀ i,∀ᶠ n in atTop,∀ maximizer,
                  markedVagueCount (D i) (periodicLocationObservation maximizer (s n) (z n) (p.2 n))=
                    markedVagueCount (D i) (MarkedPoissonSample.configuration p.1.1)

theorem bulkPeriodicWholeLocationRectangleCoupling_of_bounded
    (hC : BulkPeriodicWholeLocationBoundedRectangleCoupling) :
    BulkPeriodicWholeLocationRectangleCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz b B T hB hBb hT hBoundary s D
  let U := Ioo (-1:ℝ) 2
  have hU : IsOpen U := isOpen_Ioo
  have hIn : Icc (0:ℝ) 1⊆U := fun x hx ↦ ⟨by linarith [hx.1],by linarith [hx.2]⟩
  let V i := T i∩U
  have hV i : MeasurableSet (V i) := (hT i).inter hU.measurableSet
  have hVb i : Bornology.IsBounded (V i) := (Metric.isBounded_Ioo (-1:ℝ) 2).subset inter_subset_right
  have hFront i : uniformBlockLocationLaw (frontier (V i))=0 :=
    uniformBlockLocationLaw_frontier_inter_location_null (hBoundary i) hU hIn
  obtain ⟨P,hTarget,hMatrix,hAS⟩ := hC δ hδ hδ' W L hW hL hN hScale z hz b B V
    hB hBb hV hVb hFront
  refine ⟨P,hTarget,hMatrix,?_⟩
  have hProj : Measurable (fun p : WholeLocationCouplingSpace W L ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hSupp := ae_of_ae_map hProj.aemeasurable
    (hTarget.symm ▸ MarkedPoissonSample.ae_location_compl_null hU.measurableSet hIn)
  filter_upwards [hAS,hSupp] with p hp hP
  refine ⟨hp.1,fun i ↦ ?_⟩
  filter_upwards [hp.2 i] with n hn
  intro m
  have hSrc := markedVagueCount_orientedSpectralWindow_inter_eq_of_location_support
    (periodicLocationObservation m (s n) (z n) (p.2 n)) (b i) (B i) (T i) U
    (real_periodicLocationObservation_location_compl_null m _ _ _ hU.measurableSet hIn)
  have hPoisson := markedVagueCount_orientedSpectralWindow_inter_eq_of_location_support
    (MarkedPoissonSample.configuration p.1.1) (b i) (B i) (T i) U hP
  exact hSrc.symm.trans ((hn m).trans hPoisson)

theorem bulkPeriodicWholeLocationRectangleCoupling_of_almostSure_and_mean
    (hCoupling : BulkPeriodicWholeLocationAlmostSure)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicWholeLocationRectangleCoupling :=
  bulkPeriodicWholeLocationRectangleCoupling_of_bounded
    (bulkPeriodicWholeLocationBoundedRectangleCoupling_of_almostSure_and_mean hCoupling hMean)

end NHBandPoisson
