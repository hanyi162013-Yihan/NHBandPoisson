module

public import NHBandPoisson.PlanarBisectorNullPreimages
public import NHBandPoisson.VolumeNullCoordinateFibers
public import NHBandPoisson.PoissonFixedBisectorGapNull

/-! Prescribed Lebesgue-null subsets of positive distances almost
surely contain no separation between two nearest tie times. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Metric Set

namespace NHBandPoisson

def bisectorGapIn {I : Type*} (A : Set ℝ) (i j k l : I) : Set (I → ℂ) :=
  {x | realBisectorTime (x k,x l)-realBisectorTime (x i,x j) ∈ A}

theorem measurableSet_bisectorGapIn {I : Type*} {A : Set ℝ} (hA : MeasurableSet A) (i j k l : I) :
    MeasurableSet (bisectorGapIn A i j k l) :=
  ((measurable_realBisectorTime.comp ((measurable_pi_apply k).prodMk (measurable_pi_apply l))).sub
    (measurable_realBisectorTime.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))) hA

theorem volume_bisectorGapIn_eq_zero {n : ℕ} {A : Set ℝ} (hA : MeasurableSet A)
    (hNull : volume A = 0) (i j k l : Fin (n+1)) (hki : k ≠ i) (hkj : k ≠ j) (hkl : k ≠ l) :
    (volume : Measure (Fin (n+1) → ℂ)) (bisectorGapIn A i j k l) = 0 := by
  apply volume_pi_null_of_coordinateFibers k (measurableSet_bisectorGapIn hA _ _ _ _)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℂ) k
  intro σ
  have hRest (u : Fin (n+1)) (hu : u ≠ k) :
      ∃ b : ℂ, ∀ w : ℂ, e.symm (w,σ) u = b := by
    have hu' : u ∈ range k.succAbove := by
      simpa only [Fin.range_succAbove,mem_compl_iff,mem_singleton_iff] using hu
    obtain ⟨v,rfl⟩ := hu'
    exact ⟨σ v,by intro w; simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]⟩
  obtain ⟨a,ha⟩ := hRest i hki.symm
  obtain ⟨b,hb⟩ := hRest j hkj.symm
  obtain ⟨z,hz⟩ := hRest l hkl.symm
  let F (w : ℂ) := realBisectorTime (w,z)-realBisectorTime (a,b)
  have hFiber : (fun w : ℂ ↦ e.symm (w,σ)) ⁻¹' bisectorGapIn A i j k l = F ⁻¹' A := by
    ext w
    change (realBisectorTime (e.symm (w,σ) k,e.symm (w,σ) l) -
      realBisectorTime (e.symm (w,σ) i,e.symm (w,σ) j) ∈ A) ↔ F w ∈ A
    have hk : e.symm (w,σ) k = w := by simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [ha,hb,hz,hk]
  change (volume : Measure ℂ) ((fun w : ℂ ↦ e.symm (w,σ)) ⁻¹' bisectorGapIn A i j k l) = 0
  rw [hFiber]
  exact volume_preimage_realBisectorTime_sub_eq_zero z (realBisectorTime (a,b)) hA hNull

namespace PlanarPoissonSample

set_option maxHeartbeats 10000000 in
theorem ae_radialSpectralPoint_notMem_bisectorGapIn {A : Set ℝ} (hA : MeasurableSet A)
    (hNull : volume A = 0) :
    ∀ᵐ p ∂law, ∀ i j k l : ℕ, k ≠ i → k ≠ j → k ≠ l →
      radialSpectralPoint p ∉ bisectorGapIn A i j k l := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun l ↦ ?_
  by_cases h : k ≠ i ∧ k ≠ j ∧ k ≠ l
  · let n := max i (max j (max k l))
    let I := Fin (n+1)
    let i' : I := ⟨i,by dsimp [n]; omega⟩
    let j' : I := ⟨j,by dsimp [n]; omega⟩
    let k' : I := ⟨k,by dsimp [n]; omega⟩
    let l' : I := ⟨l,by dsimp [n]; omega⟩
    let B := bisectorGapIn A i' j' k' l'
    let F (p : State) (u : I) := radialSpectralPoint p u.val
    let V := (volume : Measure (I → ℂ)).withDensity orderedPlanarPrefixDensity
    have hB : (volume : Measure (I → ℂ)) B = 0 := volume_bisectorGapIn_eq_zero hA hNull i' j' k' l'
      (fun e ↦ h.1 (congrArg Fin.val e)) (fun e ↦ h.2.1 (congrArg Fin.val e))
      (fun e ↦ h.2.2 (congrArg Fin.val e))
    have hV : ∀ᵐ x ∂V, x ∉ B := by
      rw [ae_iff]
      simpa only [not_not,ofPred_mem_eq] using
        (withDensity_absolutelyContinuous (volume : Measure (I → ℂ)) orderedPlanarPrefixDensity) hB
    have hMP : MeasurePreserving F law V :=
      ⟨measurable_pi_iff.mpr fun q ↦ measurable_radialSpectralPoint q.val,
        map_law_radialSpectralPoint_prefix_density n⟩
    exact (hMP.quasiMeasurePreserving.ae hV).mono fun _ hp _ _ _ ↦ hp
  · exact ae_of_all _ fun _ hki hkj hkl ↦ (h ⟨hki,hkj,hkl⟩).elim

theorem ae_nearestTieTimes_gap_notMem_null {A : Set ℝ} (hA : MeasurableSet A)
    (hNull : volume A = 0) :
    ∀ᵐ p ∂law, ∀ t u : ℝ, t < u →
      t ∈ nearestTieTimes (radialSpectralPoint p) →
      u ∈ nearestTieTimes (radialSpectralPoint p) → u-t ∉ A := by
  filter_upwards [ae_radialSpectralPoint_notMem_bisectorGapIn hA hNull,
    ae_distinct_radialSpectralPoint_distances 0] with p hPairs hInj
  intro t u htu ht hu hA'
  let x := radialSpectralPoint p
  obtain ⟨i,j,hij,_,hTie⟩ := ht
  obtain ⟨k,l,hkl,_,hTie'⟩ := hu
  have hRe {a b : ℕ} {s : ℝ} (hab : a ≠ b) (he : dist (x a) (s:ℂ) = dist (x b) (s:ℂ)) :
      (x b).re ≠ (x a).re := re_ne_of_dist_eq_of_dist_zero_ne (fun h ↦ hab (hInj h)) he
  have hT : realBisectorTime (x i,x j) = t := realBisectorTime_eq_of_dist_eq (hRe hij hTie) hTie
  by_cases hk : k ≠ i ∧ k ≠ j
  · apply hPairs i j k l hk.1 hk.2 hkl
    change realBisectorTime (x k,x l)-realBisectorTime (x i,x j) ∈ A
    rwa [hT,realBisectorTime_eq_of_dist_eq (hRe hkl hTie') hTie']
  by_cases hl : l ≠ i ∧ l ≠ j
  · apply hPairs i j l k hl.1 hl.2 hkl.symm
    change realBisectorTime (x l,x k)-realBisectorTime (x i,x j) ∈ A
    rwa [hT,realBisectorTime_eq_of_dist_eq (hRe hkl.symm hTie'.symm) hTie'.symm]
  have hk' : k = i ∨ k = j := by tauto
  have hl' : l = i ∨ l = j := by tauto
  have hOther : dist (x i) (u:ℂ) = dist (x j) (u:ℂ) := by
    rcases hk' with rfl | rfl <;> rcases hl' with rfl | rfl
    · exact (hkl rfl).elim
    · exact hTie'
    · exact hTie'.symm
    · exact (hkl rfl).elim
  have hU : realBisectorTime (x i,x j) = u := realBisectorTime_eq_of_dist_eq (hRe hij hOther) hOther
  exact htu.ne (hT.symm.trans hU)

end PlanarPoissonSample

end NHBandPoisson
