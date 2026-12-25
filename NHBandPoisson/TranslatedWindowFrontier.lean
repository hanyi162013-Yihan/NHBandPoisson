module

public import NHBandPoisson.GrowingWindowMeanUpper

/-! Translation preserves window areas and frontier neighborhoods.
A finite family of bounded null-frontier windows retains vanishing
frontier error under arbitrary size-dependent translations. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

def translatedWindow (a : ℂ) (B : Set ℂ) : Set ℂ := (fun z ↦ z+a) '' B

theorem translatedWindow_eq_preimage (a : ℂ) (B : Set ℂ) :
    translatedWindow a B = (fun z ↦ z-a) ⁻¹' B := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    simpa only [mem_preimage,add_sub_cancel_right] using hw
  · intro hz
    exact ⟨z-a,hz,sub_add_cancel z a⟩

theorem measurableSet_translatedWindow (a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    MeasurableSet (translatedWindow a B) := by
  rw [translatedWindow_eq_preimage]
  exact (measurable_id.sub_const a) hB

theorem translatedWindow_subset_closedBall {a : ℂ} {B : Set ℂ} {K R : ℝ}
    (hBK : B ⊆ closedBall (0:ℂ) K) (hR : K+‖a‖ ≤ R) :
    translatedWindow a B ⊆ closedBall (0:ℂ) R := by
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  have hZ : ‖z‖ ≤ K := by simpa only [mem_closedBall,dist_zero_right] using hBK hz
  exact (norm_add_le _ _).trans ((add_le_add hZ le_rfl).trans hR)

theorem disjoint_translatedWindow_of_separation {a b : ℂ} {B D : Set ℂ} {K : ℝ}
    (hBK : B ⊆ closedBall (0:ℂ) K) (hDK : D ⊆ closedBall (0:ℂ) K)
    (hSep : 2*K < dist a b) : Disjoint (translatedWindow a B) (translatedWindow b D) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  change y+b = x+a at he
  have hX : ‖x‖ ≤ K := by simpa only [mem_closedBall,dist_zero_right] using hBK hx
  have hY : ‖y‖ ≤ K := by simpa only [mem_closedBall,dist_zero_right] using hDK hy
  have hEq : a-b = y-x := by
    calc
      a-b = (x+a)-(y+b)+(y-x) := by abel
      _ = y-x := by rw [he,sub_self,zero_add]
  rw [dist_eq_norm,hEq] at hSep
  linarith only [hSep,norm_sub_le y x,hX,hY]

theorem frontier_translatedWindow (a : ℂ) (B : Set ℂ) :
    frontier (translatedWindow a B) = translatedWindow a (frontier B) :=
  ((IsometryEquiv.addRight a).toHomeomorph.image_frontier B).symm

theorem thickening_translatedWindow (a : ℂ) (r : ℝ) (B : Set ℂ) :
    thickening r (translatedWindow a B) = translatedWindow a (thickening r B) := by
  ext z
  rw [translatedWindow_eq_preimage a (thickening r B),mem_preimage,mem_thickening_iff,mem_thickening_iff]
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,h⟩
    have he : z-a-w=z-(w+a) := by abel
    exact ⟨w,hw,by simpa only [dist_eq_norm,he] using h⟩
  · rintro ⟨w,hw,h⟩
    have he : z-a-w=z-(w+a) := by abel
    exact ⟨w+a,⟨w,hw,rfl⟩,by simpa only [dist_eq_norm,he] using h⟩

theorem volume_translatedWindow (a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    volume (translatedWindow a B) = volume B := by
  let T : ℂ ≃ᵢ ℂ := IsometryEquiv.addRight a
  have hT : Measurable T := T.continuous.measurable
  calc
    _ = ((volume:Measure ℂ).map T) (translatedWindow a B) := by
      exact congrArg (fun μ : Measure ℂ ↦ μ (translatedWindow a B)) (map_add_right_eq_self volume a).symm
    _ = _ := by
      rw [Measure.map_apply hT (measurableSet_translatedWindow a hB)]
      exact congrArg (fun S ↦ (volume:Measure ℂ) S) (preimage_image_eq B T.injective)

theorem volumeReal_thickening_frontier_translatedWindow (a : ℂ) (r : ℝ) (B : Set ℂ) :
    volume.real (thickening r (frontier (translatedWindow a B))) = volume.real (thickening r (frontier B)) := by
  rw [frontier_translatedWindow,thickening_translatedWindow,measureReal_def,measureReal_def,
    volume_translatedWindow a isOpen_thickening.measurableSet]

theorem tendsto_volumeReal_frontier_thickening {B : Set ℂ}
    (hBb : Bornology.IsBounded B) (hNull : volume (frontier B)=0) {r : ℕ → ℝ}
    (hr : ∀ n,0<r n) (hr₀ : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume.real (thickening (r n) (frontier B))) atTop (𝓝 0) := by
  have hB : Bornology.IsBounded (frontier B) := hBb.closure.subset frontier_subset_closure
  have hFin : (volume : Measure ℂ) (thickening 1 (frontier B)) ≠ ∞ :=
    (hB.thickening.isCompact_closure.measure_lt_top.trans_le' (measure_mono subset_closure)).ne
  have hR : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hr₀,Eventually.of_forall hr⟩
  have h := (tendsto_measure_thickening_of_isClosed ⟨1,zero_lt_one,hFin⟩ isClosed_frontier).comp hR
  rw [hNull] at h
  change Tendsto (fun n ↦ (volume (thickening (r n) (frontier B))).toReal) atTop (𝓝 0)
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

theorem tendsto_volumeReal_windowFrontierUnion_translated {I : Type*} [Fintype I]
    (B : I → Set ℂ) (hBb : ∀ i,Bornology.IsBounded (B i)) (hNull : ∀ i,volume (frontier (B i))=0)
    (a : ℕ → I → ℂ) {r : ℕ → ℝ} (hr : ∀ n,0<r n) (hr₀ : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume.real (windowFrontierUnion (r n) (fun i ↦ translatedWindow (a n i) (B i))))
      atTop (𝓝 0) := by
  have hLim := tendsto_finsetSum (s:=Finset.univ) (fun i _ ↦
    tendsto_volumeReal_frontier_thickening (hBb i) (hNull i) hr hr₀)
  simp only [Finset.sum_const_zero] at hLim
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ hLim
  intro n
  let S (i : I) := thickening (r n) (frontier (translatedWindow (a n i) (B i)))
  change volume.real (⋃ i,S i) ≤ _
  refine (measureReal_iUnion_fintype_le S).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ ↦
    volumeReal_thickening_frontier_translatedWindow _ _ _

end NHBandPoisson
