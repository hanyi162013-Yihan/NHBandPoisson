module

public import NHBandPoisson.PlanarVagueOpenChart
public import NHBandPoisson.ShiftedWindowConfigurationDecode

/-! Encode arbitrary planar locations in disjoint unit disks, so
the tuple of configurations can be recovered continuously. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Function
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure

def planarUnitDiskChart (a : ℂ) : ℂ ≃ₜ ball a 1 :=
  Homeomorph.unitBall.trans
    (OpenPartialHomeomorph.unitBallBall a 1 zero_lt_one).toHomeomorphSourceTarget

variable {I : Type*} [Fintype I]

def windowFamilyOpenChart (i : I) : ℂ ≃ₜ ball (windowFamilyShift 0 i) 1 :=
  planarUnitDiskChart (windowFamilyShift 0 i)

def windowFamilyChartLocation (i : I) : ℂ → ℂ :=
  openChartLocation (windowFamilyOpenChart i)

theorem measurableEmbedding_windowFamilyChartLocation (i : I) :
    MeasurableEmbedding (windowFamilyChartLocation i) :=
  measurableEmbedding_openChartLocation (windowFamilyOpenChart i) isOpen_ball

theorem disjoint_windowFamilyChartRange {i j : I} (hij : i ≠ j) :
    Disjoint (range (windowFamilyChartLocation i)) (range (windowFamilyChartLocation j)) := by
  simp only [windowFamilyChartLocation,range_openChartLocation]
  apply disjoint_left.mpr
  intro z hi hj
  have hSep : 3 ≤ dist (windowFamilyShift 0 j) (windowFamilyShift 0 i) := by
    rw [dist_eq_norm]
    simpa only [Nat.cast_zero,zero_add,mul_one] using windowFamilyShift_separation 0 hij
  have hTri := dist_triangle (windowFamilyShift 0 j) z (windowFamilyShift 0 i)
  rw [dist_comm (windowFamilyShift 0 j) z] at hTri
  have hdi := mem_ball.mp hi
  have hdj := mem_ball.mp hj
  linarith

def decodeWindowFamilyCharts (p : PlanarVagueMeasure) (i : I) : PlanarVagueMeasure :=
  readOpenChart (windowFamilyOpenChart i) isOpen_ball isBounded_ball p

theorem continuous_decodeWindowFamilyCharts : Continuous (decodeWindowFamilyCharts (I:=I)) :=
  continuous_pi fun _ ↦ continuous_readOpenChart _ _ _

theorem decodeWindowFamilyCharts_measure
    {encoded : PlanarVagueMeasure} {μ : I → Measure ℂ}
    (hEncoded : encoded.measure = ∑ j,(μ j).map (windowFamilyChartLocation j)) (i : I) :
    (decodeWindowFamilyCharts encoded i).measure = μ i := by
  classical
  let e := windowFamilyChartLocation (I:=I)
  have hE (i : I) := measurableEmbedding_windowFamilyChartLocation i
  apply Measure.ext
  intro S hS
  change (encoded.measure.comap (e i)) S = _
  rw [hEncoded,(hE i).comap_apply _ _,Measure.finsetSum_apply,Finset.sum_eq_single i]
  · rw [Measure.map_apply (hE i).measurable ((hE i).measurableSet_image.mpr hS),
      preimage_image_eq _ (hE i).injective]
  · intro j _ hji
    rw [Measure.map_apply (hE j).measurable ((hE i).measurableSet_image.mpr hS)]
    have hEmpty : e j ⁻¹' (e i '' S) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hi : e j z ∈ range (e i) := image_subset_range _ _ hz
      have hj : e j z ∈ range (e j) := mem_range_self _
      exact (disjoint_left.mp (disjoint_windowFamilyChartRange hji.symm)) hi hj
    rw [hEmpty,measure_empty]
  · simp

end NHBandPoisson
