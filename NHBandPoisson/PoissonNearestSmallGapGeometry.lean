module

public import NHBandPoisson.PoissonNearestSmallSeparationIntegral
public import NHBandPoisson.SharedNearestClosedConvexHull

/-! In the scaled radial gap coordinates, eligibility is a single
strict inequality with a continuous score. The allowed gap is bounded. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def nearestPairGapScore (r : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  2*((p.1.1+r*p.2.1)*Real.cos p.2.2-p.1.1*Real.cos p.1.2)
    - p.2.1*(2*p.1.1+r*p.2.1)

def nearestPairGapPoint (r : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ × ℂ :=
  (Complex.polarCoord.symm p.1, Complex.polarCoord.symm (p.1.1+r*p.2.1, p.2.2))

def nearestPairGapVoidArea (r : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  let z := nearestPairGapPoint r p
  volume.real (ball 0 (dist z.1 0) ∪ ball (r : ℂ) (dist z.2 (r : ℂ)))

theorem real_polarSymm (p : ℝ × ℝ) : (Complex.polarCoord.symm p).re = p.1*Real.cos p.2 := by
  rw [Complex.polarCoord_symm_apply]
  simp [Complex.mul_re, Complex.add_re, ← Complex.ofReal_cos]

theorem nearestPairGapPoint_norms {r : ℝ} (hr : 0 ≤ r) {p : (ℝ × ℝ) × (ℝ × ℝ)} (hp : p ∈ polarPairPositiveRadii) :
    ‖(nearestPairGapPoint r p).1‖ = p.1.1 ∧ ‖(nearestPairGapPoint r p).2‖ = p.1.1+r*p.2.1 := by
  have h₁ : 0 < p.1.1 := hp.1.1
  have h₂ : 0 < p.2.1 := hp.2.1
  exact ⟨(Complex.norm_polarCoord_symm p.1).trans (abs_of_pos h₁),
    (Complex.norm_polarCoord_symm _).trans (abs_of_nonneg (by positivity))⟩

theorem nearestPairGapPoint_eligible_iff {r : ℝ} (hr : 0 < r) {p : (ℝ × ℝ) × (ℝ × ℝ)} (hp : p ∈ polarPairPositiveRadii) :
    nearestPairGapPoint r p ∈ distinctNearestPairEligible 0 (r : ℂ) ↔ 0 < nearestPairGapScore r p := by
  let z := nearestPairGapPoint r p
  have hNorm := nearestPairGapPoint_norms hr.le hp
  have hGap : 0 < r*p.2.1 := mul_pos hr hp.2.1
  have hFirst : dist z.1 0 < dist z.2 0 := by
    rw [dist_zero_right, dist_zero_right, hNorm.1, hNorm.2]
    linarith only [hGap]
  have hRe₁ : z.1.re = p.1.1*Real.cos p.1.2 := real_polarSymm p.1
  have hRe₂ : z.2.re = (p.1.1+r*p.2.1)*Real.cos p.2.2 := real_polarSymm _
  have hEq : dist z.2 (r : ℂ)^2 - dist z.1 (r : ℂ)^2 = r * (-nearestPairGapScore r p) := by
    rw [sq_dist_difference_complex, hNorm.1, hNorm.2, hRe₁, hRe₂, Complex.ofReal_re, Complex.ofReal_im]
    unfold nearestPairGapScore
    ring
  change (dist z.1 0 < dist z.2 0 ∧ dist z.2 (r : ℂ) < dist z.1 (r : ℂ)) ↔ _
  rw [and_iff_right hFirst, ← sq_lt_sq₀ dist_nonneg dist_nonneg, ← sub_neg, hEq]
  change r * (-nearestPairGapScore r p) < 0 ↔ _
  calc
    _ ↔ r * (-nearestPairGapScore r p) < r * 0 := by rw [mul_zero]
    _ ↔ _ := by rw [mul_lt_mul_iff_right₀ hr, neg_neg_iff_pos]

theorem gap_lt_two_of_nearestPairGapPoint_eligible {r : ℝ} (hr : 0 < r) {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p ∈ polarPairPositiveRadii) (h : nearestPairGapPoint r p ∈ distinctNearestPairEligible 0 (r : ℂ)) :
    p.2.1 < 2 := by
  let z := nearestPairGapPoint r p
  have hNorm := nearestPairGapPoint_norms hr.le hp
  have hReal : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h1 := dist_triangle z.2 (r : ℂ) (0 : ℂ)
  have h2 := dist_triangle z.1 (0 : ℂ) (r : ℂ)
  rw [dist_zero_right, dist_zero_right, hReal, hNorm.2] at h1
  rw [dist_zero_right, dist_zero_left, hReal, hNorm.1] at h2
  have hdist : dist z.2 (r : ℂ) < dist z.1 (r : ℂ) := h.2
  have hlt : r*p.2.1 < r*2 := by linarith only [h1, h2, hdist]
  exact lt_of_mul_lt_mul_left hlt hr.le

theorem nearestPairGapVoidArea_bounds {r : ℝ} (hr : 0 ≤ r) {p : (ℝ × ℝ) × (ℝ × ℝ)} (hp : p ∈ polarPairPositiveRadii) :
    Real.pi*p.1.1^2 ≤ nearestPairGapVoidArea r p ∧
      nearestPairGapVoidArea r p ≤ Real.pi*(p.1.1+r*(p.2.1+2))^2 := by
  let z := nearestPairGapPoint r p
  let U := ball 0 (dist z.1 0) ∪ ball (r : ℂ) (dist z.2 (r : ℂ))
  have hNorm := nearestPairGapPoint_norms hr hp
  have h₁ : 0 < p.1.1 := hp.1.1
  have h₂ : 0 < p.2.1 := hp.2.1
  have hU : U ⊆ ball 0 (p.1.1+r*(p.2.1+2)) := by
    intro w hw
    rcases hw with h | h
    · apply ball_subset_ball _ h
      rw [dist_zero_right, hNorm.1]
      exact le_add_of_nonneg_right (by positivity)
    · have hReal : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr]
      have h1 := dist_triangle w (r : ℂ) (0 : ℂ)
      have h2 := dist_triangle z.2 (0 : ℂ) (r : ℂ)
      rw [dist_zero_right, dist_zero_right, hReal] at h1
      rw [dist_zero_right, dist_zero_left, hReal, hNorm.2] at h2
      apply mem_ball_zero_iff.mpr
      rw [mul_add]
      linarith only [h1, h2, mem_ball.mp h]
  change Real.pi*p.1.1^2 ≤ volume.real U ∧ volume.real U ≤ _
  constructor
  · have h : volume.real (ball (0 : ℂ) (dist z.1 0)) = Real.pi*p.1.1^2 := by
      rw [volumeReal_complex_ball 0 dist_nonneg, dist_zero_right, hNorm.1]
    rw [← h]
    exact measureReal_mono subset_union_left (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hU))
  · rw [← volumeReal_complex_ball 0 (show 0 ≤ p.1.1+r*(p.2.1+2) by positivity)]
    exact measureReal_mono hU

end NHBandPoisson.PlanarPoissonSample
