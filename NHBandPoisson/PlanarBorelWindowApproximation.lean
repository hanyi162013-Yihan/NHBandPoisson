module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Analysis.Complex.Basic

/-! Bounded Borel windows can be approximated in area by compact windows
whose frontiers have zero area. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal symmDiff

namespace NHBandPoisson

theorem exists_compact_areaNullFrontier_between {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U) :
    ∃ C,IsCompact C ∧ volume (frontier C)=0 ∧ K⊆C ∧ C⊆U := by
  classical
  have hR (x : K) : ∃ r>0,closedBall (x:ℂ) r⊆U := by
    obtain ⟨r,hr,hSub⟩ := Metric.isOpen_iff.mp hU x (hKU x.property)
    exact ⟨r/2,by positivity,(closedBall_subset_ball (by linarith : r/2<r)).trans hSub⟩
  choose r hr hSub using hR
  have hCover : K⊆⋃ x : K,ball (x:ℂ) (r x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun x : K ↦ ball (x:ℂ) (r x))
    (fun _ ↦ isOpen_ball) hCover
  let C := ⋃ x ∈ s,closedBall (x:ℂ) (r x)
  have hC : IsCompact C := s.isCompact_biUnion (fun _ _ ↦ isCompact_closedBall _ _)
  have hNull : volume (frontier C)=0 := by
    apply measure_mono_null (s.frontier_biUnion_subset (fun x : K ↦ closedBall (x:ℂ) (r x)))
    refine (measure_biUnion_null_iff s.finite_toSet.countable).mpr fun x _ ↦ ?_
    exact measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume (x:ℂ) (r x))
  exact ⟨C,hC,hNull,hs.trans (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall),
    iUnion₂_subset fun x _ ↦ hSub x⟩

theorem exists_compact_areaNullFrontier_symmDiff_lt {B U : Set ℂ}
    (hB : MeasurableSet B) (hF : (volume : Measure ℂ) B≠∞) (hU : IsOpen U) (hBU : B⊆U)
    {ε : ℝ≥0∞} (hε : ε≠0) :
    ∃ C,IsCompact C ∧ volume (frontier C)=0 ∧ C⊆U ∧ volume (B∆C)<ε := by
  have hHalf : ε/2≠0 := ENNReal.div_ne_zero.mpr ⟨hε,by norm_num⟩
  obtain ⟨K,hKB,hK,hBK⟩ := hB.exists_isCompact_sdiff_lt hF hHalf
  obtain ⟨V,hKV,hV,hVol⟩ := hK.exists_isOpen_lt_add (μ:=(volume : Measure ℂ)) hHalf
  obtain ⟨C,hC,hNull,hKC,hCV⟩ := exists_compact_areaNullFrontier_between hK (hV.inter hU)
    (subset_inter hKV (hKB.trans hBU))
  have hVK : volume (V\K)<ε/2 :=
    measure_sdiff_lt_of_lt_add hK.measurableSet.nullMeasurableSet hKV hK.measure_lt_top.ne hVol
  refine ⟨C,hC,hNull,hCV.trans inter_subset_right,?_⟩
  rw [measure_symmDiff_eq hB.nullMeasurableSet hC.measurableSet.nullMeasurableSet,← ENNReal.add_halves ε]
  exact ENNReal.add_lt_add
    ((measure_mono (sdiff_subset_sdiff Subset.rfl hKC)).trans_lt hBK)
    ((measure_mono (sdiff_subset_sdiff (hCV.trans inter_subset_left) hKB)).trans_lt hVK)

end NHBandPoisson
