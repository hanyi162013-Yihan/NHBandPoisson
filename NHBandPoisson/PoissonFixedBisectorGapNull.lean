module

public import NHBandPoisson.VolumeNullCoordinateFibers
public import NHBandPoisson.PoissonSegmentTripleTieNull
public import NHBandPoisson.RealBisectorOrder

/-! Two distinct nearest ties on the line almost surely do not
have any prescribed positive separation. One coordinate must lie
on a specified circle once the remaining points are fixed. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

def bisectorGapCircleSet {I : Type*} (s : ℝ) (i j k l : I) : Set (I → ℂ) :=
  {x | let t := realBisectorTime (x i,x j)+s
       dist (x k) (t:ℂ) = dist (x l) (t:ℂ)}

theorem measurableSet_bisectorGapCircleSet {I : Type*} (s : ℝ) (i j k l : I) :
    MeasurableSet (bisectorGapCircleSet s i j k l) := by
  have hT : Measurable (fun x : I → ℂ ↦ ((realBisectorTime (x i,x j)+s:ℝ):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_realBisectorTime.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).add_const s)
  exact measurableSet_eq_fun ((measurable_pi_apply k).dist hT) ((measurable_pi_apply l).dist hT)

theorem volume_bisectorGapCircleSet_eq_zero {n : ℕ} (s : ℝ) (i j k l : Fin (n+1))
    (hki : k ≠ i) (hkj : k ≠ j) (hkl : k ≠ l) :
    (volume : Measure (Fin (n+1) → ℂ)) (bisectorGapCircleSet s i j k l) = 0 := by
  apply volume_pi_null_of_coordinateFibers k (measurableSet_bisectorGapCircleSet _ _ _ _ _)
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
  let c : ℂ := ((realBisectorTime (a,b)+s:ℝ):ℂ)
  apply measure_mono_null (t := sphere c (dist z c)) _ (Measure.addHaar_sphere volume _ _)
  intro w hw
  change dist (e.symm (w,σ) k)
    ((realBisectorTime (e.symm (w,σ) i,e.symm (w,σ) j)+s:ℝ):ℂ) =
    dist (e.symm (w,σ) l)
      ((realBisectorTime (e.symm (w,σ) i,e.symm (w,σ) j)+s:ℝ):ℂ) at hw
  have hk : e.symm (w,σ) k = w := by simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [ha,hb,hz,hk] at hw
  exact mem_sphere.mpr hw

namespace PlanarPoissonSample

set_option maxHeartbeats 14000000 in
theorem ae_bisectorGapCircle_ne (s : ℝ) :
    ∀ᵐ p ∂law, ∀ i j k l : ℕ, k ≠ i → k ≠ j → k ≠ l →
      radialSpectralPoint p ∉ bisectorGapCircleSet s i j k l := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun l ↦ ?_
  by_cases h : k ≠ i ∧ k ≠ j ∧ k ≠ l
  · let n := max i (max j (max k l))
    let I := Fin (n+1)
    let i' : I := ⟨i,by dsimp [n]; omega⟩
    let j' : I := ⟨j,by dsimp [n]; omega⟩
    let k' : I := ⟨k,by dsimp [n]; omega⟩
    let l' : I := ⟨l,by dsimp [n]; omega⟩
    let B := bisectorGapCircleSet s i' j' k' l'
    let F (p : State) (u : I) := radialSpectralPoint p u.val
    let V := (volume : Measure (I → ℂ)).withDensity orderedPlanarPrefixDensity
    have hNull : (volume : Measure (I → ℂ)) B = 0 := volume_bisectorGapCircleSet_eq_zero s i' j' k' l'
      (fun e ↦ h.1 (congrArg Fin.val e)) (fun e ↦ h.2.1 (congrArg Fin.val e))
      (fun e ↦ h.2.2 (congrArg Fin.val e))
    have hV : ∀ᵐ x ∂V, x ∉ B := by
      rw [ae_iff]
      simpa only [not_not,ofPred_mem_eq] using
        (withDensity_absolutelyContinuous (volume : Measure (I → ℂ)) orderedPlanarPrefixDensity) hNull
    have hMP : MeasurePreserving F law V :=
      ⟨measurable_pi_iff.mpr fun q ↦ measurable_radialSpectralPoint q.val,
        map_law_radialSpectralPoint_prefix_density n⟩
    exact (hMP.quasiMeasurePreserving.ae hV).mono fun _ hp _ _ _ ↦ hp
  · exact ae_of_all _ fun _ hki hkj hkl ↦ (h ⟨hki,hkj,hkl⟩).elim

theorem ae_no_nearestTieTimes_fixed_gap {s : ℝ} (hs : 0 < s) :
    ∀ᵐ p ∂law, ∀ t : ℝ, t ∈ nearestTieTimes (radialSpectralPoint p) →
      t+s ∉ nearestTieTimes (radialSpectralPoint p) := by
  filter_upwards [ae_bisectorGapCircle_ne s,ae_distinct_radialSpectralPoint_distances 0] with p hC hInj
  intro t ht hNext
  let x := radialSpectralPoint p
  obtain ⟨i,j,hij,_,hTie⟩ := ht
  obtain ⟨k,l,hkl,_,hTie'⟩ := hNext
  have hD : dist (x i) 0 ≠ dist (x j) 0 := fun h ↦ hij (hInj h)
  have hT : realBisectorTime (x i,x j) = t :=
    realBisectorTime_eq_of_dist_eq (re_ne_of_dist_eq_of_dist_zero_ne hD hTie) hTie
  by_cases hk : k ≠ i ∧ k ≠ j
  · apply hC i j k l hk.1 hk.2 hkl
    change dist (x k) ((realBisectorTime (x i,x j)+s:ℝ):ℂ) =
      dist (x l) ((realBisectorTime (x i,x j)+s:ℝ):ℂ)
    rwa [hT]
  by_cases hl : l ≠ i ∧ l ≠ j
  · apply hC i j l k hl.1 hl.2 hkl.symm
    change dist (x l) ((realBisectorTime (x i,x j)+s:ℝ):ℂ) =
      dist (x k) ((realBisectorTime (x i,x j)+s:ℝ):ℂ)
    rw [hT]
    exact hTie'.symm
  have hk' : k = i ∨ k = j := by tauto
  have hl' : l = i ∨ l = j := by tauto
  have hOther : dist (x i) ((t+s:ℝ):ℂ) = dist (x j) ((t+s:ℝ):ℂ) := by
    rcases hk' with rfl | rfl <;> rcases hl' with rfl | rfl
    · exact (hkl rfl).elim
    · exact hTie'
    · exact hTie'.symm
    · exact (hkl rfl).elim
  have he : t = t+s := equalDistanceTimes_subsingleton hD hTie hOther
  linarith

end PlanarPoissonSample

end NHBandPoisson
