module

public import NHBandPoisson.PoissonSharedNearestWindowFormula

/-! The union of the two competitor disks always has area at least
half the squared separation times pi. Points near the midpoint give
a matching upper bound at the quadratic scale. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem disjoint_complex_ball_of_add_radius_le_dist {a b : ℂ} {s t : ℝ} (h : s + t ≤ dist a b) :
    Disjoint (ball a s) (ball b t) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have hDist := dist_triangle a z b
  have ha := mem_ball.mp hz
  have hb := mem_ball.mp hz'
  rw [dist_comm z a] at ha
  linarith only [hDist, ha, hb, h]

theorem real_pi_mul_dist_sq_div_two_le_sharedNearestDiskArea (a b z : ℂ) :
    Real.pi * (dist a b)^2 / 2 ≤ volume.real (ball a (dist z a) ∪ ball b (dist z b)) := by
  let r := dist a b
  let s := min (dist z a) r
  let t := r - s
  have hs : 0 ≤ s := le_min dist_nonneg dist_nonneg
  have ht : 0 ≤ t := sub_nonneg.mpr (min_le_right _ _)
  have hsum : s + t = r := by simp [t]
  have hsa : s ≤ dist z a := min_le_left _ _
  have htb : t ≤ dist z b := by
    by_cases h : dist z a ≤ r
    · have hTri : r ≤ dist z a + dist z b := by simpa only [r, dist_comm a z] using dist_triangle a z b
      rw [show t = r - dist z a from by simp [t, s, min_eq_left h]]
      linarith only [hTri]
    · rw [show t = 0 from by simp [t, s, min_eq_right (le_of_not_ge h)]]
      exact dist_nonneg
  let U := ball a s ∪ ball b t
  let V := ball a (dist z a) ∪ ball b (dist z b)
  have hSub : U ⊆ V := union_subset_union (ball_subset_ball hsa) (ball_subset_ball htb)
  have hVb : Bornology.IsBounded V := isBounded_ball.union isBounded_ball
  have hArea : volume.real U = Real.pi * s^2 + Real.pi * t^2 := by
    have hDis := disjoint_complex_ball_of_add_radius_le_dist (hsum.le : s + t ≤ dist a b)
    unfold U
    rw [measureReal_union hDis measurableSet_ball measure_ball_lt_top.ne measure_ball_lt_top.ne,
      volumeReal_complex_ball a hs, volumeReal_complex_ball b ht]
  refine le_trans ?_ ((hArea.symm).trans_le (measureReal_mono hSub (FinitePlanarPoisson.boundedWindow_volume_lt_top hVb).ne))
  change Real.pi * r^2 / 2 ≤ Real.pi * s^2 + Real.pi * t^2
  rw [← hsum, ← mul_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (s - t)]) Real.pi_pos.le

theorem sharedNearestDiskArea_le_around_real_midpoint {r η : ℝ} (hr : 0 ≤ r)
    {z : ℂ} (hz : z ∈ ball ((r/2 : ℝ) : ℂ) η) :
    volume.real (ball 0 (dist z (0 : ℂ)) ∪ ball (r : ℂ) (dist z (r : ℂ))) ≤
      2 * Real.pi * (r/2 + η)^2 := by
  let m : ℂ := ((r/2 : ℝ) : ℂ)
  have hM0 : dist m (0 : ℂ) = r / 2 := by
    rw [dist_zero_right, show m = ((r/2 : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hM1 : dist m (r : ℂ) = r / 2 := by
    rw [dist_eq_norm, show m = ((r/2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub,
      show r / 2 - r = -(r/2) from by ring, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
  have h0 := (dist_triangle z m (0 : ℂ)).trans_lt (add_lt_add_of_lt_of_le (mem_ball.mp hz) hM0.le)
  have h1 := (dist_triangle z m (r : ℂ)).trans_lt (add_lt_add_of_lt_of_le (mem_ball.mp hz) hM1.le)
  have hr0 : dist z (0 : ℂ) ≤ r / 2 + η := by linarith only [h0]
  have hr1 : dist z (r : ℂ) ≤ r / 2 + η := by linarith only [h1]
  refine (measureReal_union_le _ _).trans ?_
  rw [volumeReal_complex_ball 0 dist_nonneg, volumeReal_complex_ball (r : ℂ) dist_nonneg]
  have hSq0 := (sq_le_sq₀ dist_nonneg (dist_nonneg.trans hr0)).mpr hr0
  have hSq1 := (sq_le_sq₀ dist_nonneg (dist_nonneg.trans hr1)).mpr hr1
  nlinarith only [mul_le_mul_of_nonneg_left hSq0 Real.pi_pos.le, mul_le_mul_of_nonneg_left hSq1 Real.pi_pos.le]

end NHBandPoisson.PlanarPoissonSample
