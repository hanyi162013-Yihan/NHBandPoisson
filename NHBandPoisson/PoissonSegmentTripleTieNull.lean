module

public import NHBandPoisson.FiniteSegmentWinnerStability
public import NHBandPoisson.PoissonOrderedPlanePrefixDensity
public import NHBandPoisson.PoissonRadialDistinctness

/-! Along a prescribed real segment, no three distinct Poisson atoms
are equidistant at any center, almost surely. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

private theorem volume_equalDistanceTripleSlice_zero (u v : ℂ) (r : ℝ)
    (h : dist u 0 ≠ dist v 0) :
    (volume : Measure ℂ) {w | ∃ t ∈ Icc 0 r,
      dist u (t : ℂ) = dist v (t : ℂ) ∧ dist u (t : ℂ) = dist w (t : ℂ)} = 0 := by
  let T : Set ℝ := {t | dist u (t : ℂ) = dist v (t : ℂ)}
  have hT : T.Subsingleton := equalDistanceTimes_subsingleton h
  rcases T.eq_empty_or_nonempty with ht | ⟨t₀, ht₀⟩
  · have hEmpty : {w : ℂ | ∃ t ∈ Icc 0 r,
        dist u (t : ℂ) = dist v (t : ℂ) ∧ dist u (t : ℂ) = dist w (t : ℂ)} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro w ⟨t,_,huv,_⟩
        have ht' : t ∈ T := huv
        rw [ht] at ht'
        exact ht'
    rw [hEmpty, measure_empty]
  · apply measure_mono_null (t := sphere (t₀ : ℂ) (dist u (t₀ : ℂ))) _
      (Measure.addHaar_sphere volume _ _)
    rintro w ⟨t,_,huv,huw⟩
    have he : t = t₀ := hT huv ht₀
    exact mem_sphere.mpr (he ▸ huw.symm)

private def tripleTieSet {I : Type*} (r : ℝ) (i j k : I) : Set (I → ℂ) :=
  {x | dist (x i) 0 ≠ dist (x j) 0 ∧
    ∃ t ∈ Icc 0 r, dist (x i) (t : ℂ) = dist (x j) (t : ℂ) ∧
      dist (x i) (t : ℂ) = dist (x k) (t : ℂ)}

private theorem measurableSet_tripleTieSet {I : Type*} [Countable I] (r : ℝ) (i j k : I) :
    MeasurableSet (tripleTieSet r i j k) := by
  let A : Set ((I → ℂ) × ℝ) :=
    {p | dist (p.1 i) (p.2 : ℂ) = dist (p.1 j) (p.2 : ℂ) ∧
      dist (p.1 i) (p.2 : ℂ) = dist (p.1 k) (p.2 : ℂ)}
  have hD (l : I) : Continuous (fun p : (I → ℂ) × ℝ ↦ dist (p.1 l) (p.2 : ℂ)) :=
    ((continuous_apply l).comp continuous_fst).dist (Complex.continuous_ofReal.comp continuous_snd)
  have hA : IsClosed A := (isClosed_eq (hD i) (hD j)).inter (isClosed_eq (hD i) (hD k))
  exact ((isClosed_eq ((continuous_apply i).dist continuous_const)
    ((continuous_apply j).dist continuous_const)).measurableSet.compl).inter
    (isClosed_exists_mem_Icc_of_isClosed (a := 0) (b := r) hA).measurableSet

private theorem volume_tripleTieSet_eq_zero {n : ℕ} (r : ℝ) (i j k : Fin (n+1))
    (hik : i ≠ k) (hjk : j ≠ k) :
    (volume : Measure (Fin (n+1) → ℂ)) (tripleTieSet r i j k) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℂ) k
  let B := tripleTieSet r i j k
  let A := e.symm ⁻¹' B
  have hA : MeasurableSet A := e.symm.measurable (measurableSet_tripleTieSet _ _ _ _)
  have he : MeasurePreserving e (volume : Measure (Fin (n+1) → ℂ))
      ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ volume) k
  have hMap : (volume : Measure (Fin (n+1) → ℂ)) B =
      ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) A := by
    have hPre : e ⁻¹' A = B := by
      ext q
      change e.symm (e q) ∈ B ↔ q ∈ B
      rw [e.symm_apply_apply]
    rw [← he.map_eq, Measure.map_apply e.measurable hA, hPre]
  have hi : i ∈ range k.succAbove := by simpa only [Fin.range_succAbove, mem_compl_iff, mem_singleton_iff] using hik
  have hj : j ∈ range k.succAbove := by simpa only [Fin.range_succAbove, mem_compl_iff, mem_singleton_iff] using hjk
  obtain ⟨i',hi'⟩ := hi
  obtain ⟨j',hj'⟩ := hj
  have hI (w : ℂ) (σ : Fin n → ℂ) : (e.symm (w,σ)) i = σ i' := by
    rw [← hi']
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hJ (w : ℂ) (σ : Fin n → ℂ) : (e.symm (w,σ)) j = σ j' := by
    rw [← hj']
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hK (w : ℂ) (σ : Fin n → ℂ) : (e.symm (w,σ)) k = w := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [hMap, Measure.prod_apply_symm hA]
  suffices hZero : ∀ σ : Fin n → ℂ, (volume : Measure ℂ) ((fun w : ℂ ↦ (w,σ)) ⁻¹' A) = 0 by
    simp_rw [hZero,lintegral_zero]
  intro σ
  by_cases h : dist (σ i') 0 ≠ dist (σ j') 0
  · apply measure_mono_null _ (volume_equalDistanceTripleSlice_zero (σ i') (σ j') r h)
    intro w hw
    change e.symm (w,σ) ∈ B at hw
    obtain ⟨_,t,ht,huv,huw⟩ := hw
    rw [hI,hJ] at huv
    rw [hI,hK] at huw
    exact ⟨t,ht,huv,huw⟩
  · have hEmpty : (fun w : ℂ ↦ (w,σ)) ⁻¹' A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      change e.symm (w,σ) ∈ B at hw
      have hn := hw.1
      rw [hI,hJ] at hn
      exact h hn
    rw [hEmpty,measure_empty]

namespace PlanarPoissonSample

set_option maxHeartbeats 10000000 in
theorem ae_no_tripleEqualDistance_on_segment (r : ℝ) :
    ∀ᵐ p ∂law, ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
      ∀ t ∈ Icc 0 r, dist (radialSpectralPoint p i) (t : ℂ) = dist (radialSpectralPoint p j) (t : ℂ) →
        dist (radialSpectralPoint p i) (t : ℂ) ≠ dist (radialSpectralPoint p k) (t : ℂ) := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ ?_
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · let n := max i (max j k)
    let I := Fin (n+1)
    let i' : I := ⟨i,by dsimp [n]; omega⟩
    let j' : I := ⟨j,by dsimp [n]; omega⟩
    let k' : I := ⟨k,by dsimp [n]; omega⟩
    let B := tripleTieSet r i' j' k'
    let F (p : State) (i : I) := radialSpectralPoint p i.val
    let V := (volume : Measure (I → ℂ)).withDensity orderedPlanarPrefixDensity
    have hNull : (volume : Measure (I → ℂ)) B = 0 := volume_tripleTieSet_eq_zero r i' j' k'
      (fun he ↦ h.2.1 (congrArg Fin.val he)) (fun he ↦ h.2.2 (congrArg Fin.val he))
    have hV : ∀ᵐ x ∂V, x ∉ B := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using
        (withDensity_absolutelyContinuous (volume : Measure (I → ℂ)) orderedPlanarPrefixDensity) hNull
    have hMP : MeasurePreserving F law V :=
      ⟨measurable_pi_iff.mpr fun q ↦ measurable_radialSpectralPoint q.val,
        map_law_radialSpectralPoint_prefix_density n⟩
    filter_upwards [hMP.quasiMeasurePreserving.ae hV,ae_distinct_radialSpectralPoint_distances 0] with p hp hInj
    intro _ _ _ t ht huv huw
    exact hp ⟨fun he ↦ h.1 (hInj he),t,ht,huv,huw⟩
  · exact ae_of_all _ fun _ ha hb hc ↦ (h ⟨ha,hb,hc⟩).elim

end PlanarPoissonSample

end NHBandPoisson
