module

public import NHBandPoisson.FiniteObservationBackwardGaps
public import NHBandPoisson.BulkMovingAffineIntervalWindows

/-! With finitely many distinct limiting times, the internal
predecessor labels survive perturbation and their gaps converge. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem measure_finiteObservationOfAtoms_count {I : Type*} [Fintype I] {T : I → ℝ}
    (hT : Injective T) :
    (locallyFiniteOrZeroRealMeasure (FiniteBorelObservation.ofAtoms Finset.univ T).finiteMeasure.toMeasure).measure =
      Measure.count.restrict (range T) := by
  rw [locallyFiniteOrZeroRealMeasure_of_finite,count_restrict_range_eq_sum_dirac hT]
  rfl

theorem finiteObservationOfAtoms_backwardGap_lt_top_iff {I : Type*} [Fintype I]
    {T : I → ℝ} (hT : Injective T) (i : I) :
    finiteObservationBackwardGap (FiniteBorelObservation.ofAtoms Finset.univ T) (T i) < ∞ ↔
      ∃ j, T j < T i := by
  rw [finiteObservationBackwardGap,backwardGapOfMeasure_count_lt_top_iff _
    (measure_finiteObservationOfAtoms_count hT)]
  constructor
  · rintro ⟨_,hj,⟨j,rfl⟩⟩
    exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨T j,hj,mem_range_self _⟩

theorem finiteObservationOfAtoms_backwardGap_eq_of_greatest {I : Type*} [Fintype I]
    {T : I → ℝ} (hT : Injective T) (i j : I) (hj : IsGreatest (Iio (T i) ∩ range T) (T j)) :
    finiteObservationBackwardGap (FiniteBorelObservation.ofAtoms Finset.univ T) (T i) =
      ENNReal.ofReal (T i-T j) :=
  backwardGapOfMeasure_count_eq_of_isGreatest _ (measure_finiteObservationOfAtoms_count hT) hj

set_option maxHeartbeats 8500000 in
theorem tendsto_finiteObservationBackwardGapMarks_ofAtoms
    {I : Type*} [Fintype I] {T : I → ℝ} (hT : Injective T)
    {X : ℕ → I → ℝ} (hX : Tendsto X atTop (𝓝 T)) :
    Tendsto (fun n ↦ finiteObservationBackwardGapMarks
      (FiniteBorelObservation.ofAtoms Finset.univ (X n))) atTop
      (𝓝 (finiteObservationBackwardGapMarks (FiniteBorelObservation.ofAtoms Finset.univ T))) := by
  classical
  let G (F : I → ℝ) (i : I) := finiteObservationBackwardGap (FiniteBorelObservation.ofAtoms Finset.univ F) (F i)
  let S := Finset.univ.filter (fun i ↦ ∃ j, T j < T i)
  have hOrd : ∀ᶠ n in atTop, ∀ i j, X n i < X n j ↔ T i < T j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · simp [he]
    · exact eventually_lt_iff_of_tendsto_of_ne (tendsto_pi_nhds.mp hX i)
        (tendsto_pi_nhds.mp hX j) (fun h ↦ he (hT h))
  have hPart : ∀ᶠ n in atTop, Injective (X n) ∧ ∀ i j, X n i < X n j ↔ T i < T j := by
    filter_upwards [hOrd] with n h
    have hInj : Injective (X n) := by
      intro i j he
      apply hT
      rcases lt_trichotomy (T i) (T j) with h₁ | h₁ | h₁
      · exact (((h i j).mpr h₁).ne he).elim
      · exact h₁
      · exact (((h j i).mpr h₁).ne he.symm).elim
    exact ⟨hInj,h⟩
  have hNear : Tendsto (fun n ↦ G (X n)) atTop (𝓝 (G T)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hp : ∃ j, T j < T i
    · let A := Iio (T i) ∩ range T
      have hA : A.Finite := (finite_range T).subset inter_subset_right
      obtain ⟨j,hj⟩ := hp
      obtain ⟨t,ht⟩ := hA.isCompact.exists_isGreatest (show A.Nonempty from ⟨T j,hj,mem_range_self j⟩)
      obtain ⟨j',rfl⟩ := ht.1.2
      have hLim : G T i = ENNReal.ofReal (T i-T j') :=
        finiteObservationOfAtoms_backwardGap_eq_of_greatest hT i j' ht
      rw [hLim]
      apply ((ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_pi_nhds.mp hX i).sub
        (tendsto_pi_nhds.mp hX j'))).congr'
      filter_upwards [hPart] with n ⟨hInj,hN⟩
      have hjN : IsGreatest (Iio (X n i) ∩ range (X n)) (X n j') := by
        refine ⟨⟨(hN j' i).mpr ht.1.1,mem_range_self _⟩,?_⟩
        rintro _ ⟨hk,⟨k,rfl⟩⟩
        apply not_lt.mp
        intro hBad
        exact (ht.2 ⟨(hN k i).mp hk,mem_range_self k⟩).not_gt ((hN j' k).mp hBad)
      exact (finiteObservationOfAtoms_backwardGap_eq_of_greatest hInj i j' hjN).symm
    · have hTop : G T i = ∞ :=
        not_lt_top_iff.mp (fun h ↦ hp ((finiteObservationOfAtoms_backwardGap_lt_top_iff hT i).mp h))
      rw [hTop]
      apply tendsto_const_nhds.congr'
      filter_upwards [hPart] with n ⟨hInj,hN⟩
      apply Eq.symm
      apply not_lt_top_iff.mp
      intro h
      obtain ⟨j,hj⟩ := (finiteObservationOfAtoms_backwardGap_lt_top_iff hInj i).mp h
      exact hp ⟨j,(hN j i).mp hj⟩
  have hBase : (Finset.univ.filter (fun i ↦ G T i < ∞)) = S := by
    apply Finset.filter_congr
    intro i _
    exact finiteObservationOfAtoms_backwardGap_lt_top_iff hT i
  rw [finiteObservationBackwardGapMarks_ofAtoms]
  change Tendsto _ atTop (𝓝 (FiniteBorelObservation.ofAtoms (Finset.univ.filter (fun i ↦ G T i < ∞)) (G T)))
  rw [hBase]
  apply ((FiniteBorelObservation.continuous_ofAtoms S).tendsto (G T)).comp hNear |>.congr'
  filter_upwards [hPart] with n ⟨hInj,hN⟩
  have hSet : Finset.univ.filter (fun i ↦ G (X n) i < ∞) = S := by
    apply Finset.filter_congr
    intro i _
    exact (finiteObservationOfAtoms_backwardGap_lt_top_iff hInj i).trans (exists_congr fun j ↦ hN j i)
  rw [finiteObservationBackwardGapMarks_ofAtoms]
  change FiniteBorelObservation.ofAtoms S (G (X n)) =
    FiniteBorelObservation.ofAtoms (Finset.univ.filter (fun i ↦ G (X n) i < ∞)) (G (X n))
  rw [hSet]

end NHBandPoisson
