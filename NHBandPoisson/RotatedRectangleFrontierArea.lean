module

public import NHBandPoisson.PlanarRectangleLayer
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Topology.MetricSpace.Thickening

/-! Linear area bounds for neighborhoods of the frontiers of rectangles
in any orientation. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

theorem thickening_frontier_subset_of_ball_constant {S T : Set ℂ} {r : ℝ}
    (hConst : ∀ w∉T,∀ v∈ball w r,v∈S ↔ w∈S) :
    thickening r (frontier S)⊆T := by
  intro w hw
  by_contra hn
  obtain ⟨v,hv,hDist⟩ := mem_thickening_iff.mp hw
  have hV : v∈ball w r := mem_ball.mpr (by rwa [dist_comm])
  by_cases hW : w∈S
  · have hB : ball w r⊆S := fun z hz ↦ (hConst w hn z hz).mpr hW
    exact hv.2 (interior_maximal hB isOpen_ball hV)
  · have hB : ball w r⊆Sᶜ := fun z hz he ↦ hW ((hConst w hn z hz).mp he)
    have hInt : v∈interior Sᶜ := interior_maximal hB isOpen_ball hV
    rw [interior_compl] at hInt
    exact hInt hv.1

theorem volumeReal_thickening_frontier_rotatedRectangle_le (φ : Circle)
    {a b c d r : ℝ} (hab : a≤b) (hcd : c≤d) (hr : 0≤r) :
    let S := (rotation φ) ⁻¹' planarRectangle a b c d
    volume.real (thickening r (frontier S))≤4*r*((b-a)+(d-c)+4*r) := by
  intro S
  let T := (rotation φ) ⁻¹' planarRectangleLayer a b c d r
  have hSub : thickening r (frontier S)⊆T := by
    apply thickening_frontier_subset_of_ball_constant
    intro w hw v hv
    have hV : rotation φ v∈ball (rotation φ w) r := by
      rw [mem_ball,(rotation φ).isometry.dist_eq]
      exact mem_ball.mp hv
    exact mem_planarRectangle_iff_of_ball_of_notMem_layer hr hw hV
  have hT : volume T=volume (planarRectangleLayer a b c d r) :=
    (rotation φ).measurePreserving.measure_preimage
      (measurableSet_planarRectangleLayer _ _ _ _ _).nullMeasurableSet
  have hBound : volume T≤ENNReal.ofReal (4*r*((b-a)+(d-c)+4*r)) := by
    rw [hT]
    exact volume_planarRectangleLayer_le hab hcd hr
  have hFin : volume T≠∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound
  have h₀ : 0≤4*r*((b-a)+(d-c)+4*r) :=
    mul_nonneg (by positivity) (by linarith)
  exact (measureReal_mono hSub hFin).trans (ENNReal.toReal_le_of_le_ofReal h₀ hBound)

theorem rotatedRectangle_subset_closedBall {φ : Circle} {a b c d R : ℝ}
    (ha : -R≤a) (hb : b≤R) (hc : -R≤c) (hd : d≤R) :
    (rotation φ) ⁻¹' planarRectangle a b c d⊆closedBall (0:ℂ) (2*R) := by
  intro w hw
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := mem_planarRectangle.mp hw
  rw [mem_closedBall,dist_zero_right]
  calc
    ‖w‖=‖rotation φ w‖ := ((rotation φ).norm_map w).symm
    _≤|(rotation φ w).re|+|(rotation φ w).im| := Complex.norm_le_abs_re_add_abs_im _
    _≤_ := by
      have hRe : |(rotation φ w).re|≤R := abs_le.mpr ⟨ha.trans h₁.le,h₂.le.trans hb⟩
      have hIm : |(rotation φ w).im|≤R := abs_le.mpr ⟨hc.trans h₃.le,h₄.le.trans hd⟩
      linarith only [hRe,hIm]

end NHBandPoisson
