module

public import NHBandPoisson.PlanarGridFrontierArea
public import Mathlib.MeasureTheory.Measure.Regular

/-! Approximation of bounded Borel windows by finite unions of open
rectangles with linear frontier-neighborhood area. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal BigOperators symmDiff

namespace NHBandPoisson

theorem isOpen_planarRectangle (a b c d : ℝ) : IsOpen (planarRectangle a b c d) :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage Complex.equivRealProdCLM.continuous

theorem exists_planarRectangle_mem_subset_open {U : Set ℂ} (hU : IsOpen U)
    {z : ℂ} (hz : z∈U) :
    ∃ a b c d : ℝ,a≤b ∧ c≤d ∧ z∈planarRectangle a b c d ∧ planarRectangle a b c d⊆U := by
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  refine ⟨z.re-r/2,z.re+r/2,z.im-r/2,z.im+r/2,by linarith,by linarith,?_,?_⟩
  · exact mem_planarRectangle.mpr ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · intro w hw
    apply hBall
    rw [mem_ball,dist_eq_norm]
    obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := mem_planarRectangle.mp hw
    refine (Complex.norm_le_abs_re_add_abs_im (w-z)).trans_lt ?_
    rw [Complex.sub_re,Complex.sub_im]
    have hRe : |w.re-z.re|<r/2 := abs_lt.mpr ⟨by linarith only [ha],by linarith only [hb]⟩
    have hIm : |w.im-z.im|<r/2 := abs_lt.mpr ⟨by linarith only [hc],by linarith only [hd]⟩
    linarith only [hRe,hIm]

theorem volumeReal_thickening_frontier_iUnion_le {I : Type*} [Fintype I]
    {B : I→Set ℂ} {R r : ℝ} (hr : r≤1) (hBR : ∀ i,B i⊆closedBall (0:ℂ) R) :
    volume.real (thickening r (frontier (⋃ i,B i)))≤
      ∑ i,volume.real (thickening r (frontier (B i))) := by
  let U (i : I) := thickening r (frontier (B i))
  have hFront : frontier (⋃ i,B i)⊆⋃ i,frontier (B i) := by
    simpa using (Finset.univ.frontier_biUnion_subset B)
  have hSub : thickening r (frontier (⋃ i,B i))⊆⋃ i,U i := by
    intro z hz
    obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hFront hw)
    exact Set.mem_iUnion.mpr ⟨i,mem_thickening_iff.mpr ⟨w,hi,hd⟩⟩
  have hPos : (⋃ i,U i)⊆closedBall (0:ℂ) (R+1) :=
    windowFrontierUnion_subset_closedBall_add_one hr hBR
  have hFin : volume (⋃ i,U i)≠∞ := ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
    (measure_mono hPos)
  have hFinI (i : I) : volume (U i)≠∞ :=
    ne_top_of_le_ne_top hFin (measure_mono (subset_iUnion U i))
  refine (measureReal_mono hSub hFin).trans ?_
  have hMass := measure_iUnion_le (μ:=volume) U
  rw [tsum_fintype] at hMass
  change (volume (⋃ i,U i)).toReal≤∑ i,(volume (U i)).toReal
  rw [← ENNReal.toReal_sum (fun i _ ↦ hFinI i)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ ↦ hFinI i)) hMass

set_option maxHeartbeats 1700000 in
/-- A bounded Borel set can be approximated in area by open windows
whose frontier neighborhoods have a linear area bound. -/
theorem exists_regularPlanarWindowApproximation {R : ℝ} {B : Set ℂ} (hB : MeasurableSet B)
    (hBQ : B⊆planarRectangle (-R) R (-R) R) {ε : ℝ} (hε : 0<ε) :
    ∃ D : Set ℂ,IsOpen D ∧ D⊆planarRectangle (-R) R (-R) R ∧ volume.real (B∆D)<ε ∧
      ∃ P≥0,∀ r∈Ioc (0:ℝ) 1,volume.real (thickening r (frontier D))≤P*r := by
  classical
  let Q := planarRectangle (-R) R (-R) R
  have hQ : IsOpen Q := isOpen_planarRectangle _ _ _ _
  have hBFin : volume B≠∞ := ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) (2*R)).measure_lt_top.ne
    (measure_mono (hBQ.trans planarSquare_subset_closedBall))
  let η := ENNReal.ofReal (ε/2)
  have hη : η≠0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨K,hKB,hK,hSmallK⟩ := hB.exists_isCompact_sdiff_lt hBFin hη
  obtain ⟨O,hBO,hO,hOf,hSmallO⟩ := hB.exists_isOpen_sdiff_lt hBFin hη
  let V := O∩Q
  have hV : IsOpen V := hO.inter hQ
  have hKV : K⊆V := hKB.trans (subset_inter hBO hBQ)
  choose a b c d hab hcd hCenter hNear using
    (fun x : K ↦ exists_planarRectangle_mem_subset_open hV (hKV x.property))
  let C (x : K) := planarRectangle (a x) (b x) (c x) (d x)
  have hC (x : K) : IsOpen (C x) := isOpen_planarRectangle _ _ _ _
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover C hC
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z,hz⟩,hCenter ⟨z,hz⟩⟩)
  let D := ⋃ x : s,C x.val
  have hKD : K⊆D := by
    intro z hz
    obtain ⟨x,hx,hzC⟩ := Set.mem_iUnion₂.mp (hs hz)
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hzC⟩
  have hD : IsOpen D := isOpen_iUnion fun x : s ↦ hC x.val
  have hDV : D⊆V := iUnion_subset fun x : s ↦ hNear x.val
  have hDO : D⊆O := hDV.trans inter_subset_left
  have hDQ : D⊆Q := hDV.trans inter_subset_right
  have hSub : B∆D⊆(B\K)∪(O\B) := by
    intro z hz
    rcases mem_symmDiff.mp hz with h|h
    · exact Or.inl ⟨h.1,fun hzK ↦ h.2 (hKD hzK)⟩
    · exact Or.inr ⟨hDO h.1,h.2⟩
  have hBK : volume (B\K)≠∞ := ne_top_of_lt hSmallK
  have hOB : volume (O\B)≠∞ := ne_top_of_lt hSmallO
  have hUFin : volume ((B\K)∪(O\B))≠∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hBK,hOB⟩) (measure_union_le _ _)
  have hKBreal : volume.real (B\K)<ε/2 :=
    (ENNReal.toReal_lt_toReal hBK ENNReal.ofReal_ne_top).mpr hSmallK |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hOBreal : volume.real (O\B)<ε/2 :=
    (ENNReal.toReal_lt_toReal hOB ENNReal.ofReal_ne_top).mpr hSmallO |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hSmall : volume.real (B∆D)<ε :=
    ((measureReal_mono hSub hUFin).trans (measureReal_union_le _ _)).trans_lt (by linarith)
  refine ⟨D,hD,hDQ,hSmall,?_⟩
  let P (x : s) := 4*((b x.val-a x.val)+(d x.val-c x.val)+4)
  have hP (x : s) : 0≤P x := by
    unfold P
    nlinarith only [hab x.val,hcd x.val]
  refine ⟨∑ x,P x,Finset.sum_nonneg (fun x _ ↦ hP x),?_⟩
  intro r hr
  have hCR (x : s) : C x.val⊆closedBall (0:ℂ) (2*R) :=
    (hNear x.val).trans (inter_subset_right.trans planarSquare_subset_closedBall)
  refine (volumeReal_thickening_frontier_iUnion_le hr.2 hCR).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have he : volume.real (thickening r (frontier (C x.val)))≤
      4*r*((b x.val-a x.val)+(d x.val-c x.val)+4*r) := by
    simpa [C,rotation_apply] using
      (volumeReal_thickening_frontier_rotatedRectangle_le (1:Circle) (hab x.val) (hcd x.val) hr.1.le)
  refine he.trans ?_
  calc
    _≤4*r*((b x.val-a x.val)+(d x.val-c x.val)+4) :=
      mul_le_mul_of_nonneg_left (by linarith only [hr.2]) (mul_nonneg (by norm_num) hr.1.le)
    _=_ := by unfold P; ring

end NHBandPoisson
