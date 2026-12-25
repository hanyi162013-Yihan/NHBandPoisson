module

public import NHBandPoisson.GinibreWishartNormTail
public import NHBandPoisson.LogOneAddQuadraticBounds

/-! The fixed-rank Wishart tail is quadratic near the identity, with
constants independent of the width. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

theorem sq_div_four_le_ginibreWishartTwoSidedRate {u : ℝ} (h₀ : 0≤u) (h₁ : u<1) :
    u^2/4≤ginibreWishartTwoSidedRate u := by
  unfold ginibreWishartTwoSidedRate
  apply le_min
  · exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)).trans
      (log_one_add_quadratic_defect_bounds h₀).1
  · let v := u/(1-u)
    have hD : 0<1-u := by linarith
    have hv : 0≤v := div_nonneg h₀ hD.le
    have he : 1+v=(1-u)⁻¹ := by unfold v; field_simp; ring
    have h := Real.le_log_one_add_of_nonneg hv
    rw [he,Real.log_inv] at h
    have hR : 2*v/(v+2)-u=u^2/(2-u) := by
      unfold v
      have h₂ : 0<2-u := by linarith
      field_simp
      ring
    refine le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith : 0<2-u)
      (by linarith : 2-u≤4)) ?_
    linarith only [hR,h]

variable {k W : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreWishartClippedDeviationSq (R : M) : ℝ :=
  min 1 (‖R-(1:M)‖^2)

theorem ginibreWishartClippedDeviationSq_nonneg (R : M) :
    0≤ginibreWishartClippedDeviationSq R := le_min zero_le_one (sq_nonneg _)

theorem measurable_ginibreWishartClippedDeviationSq :
    Measurable (ginibreWishartClippedDeviationSq (k:=k)) := by
  have h : Measurable (fun R : M ↦ fun i j : Fin k ↦ R i j-(1:M) i j) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).sub_const _
  unfold ginibreWishartClippedDeviationSq
  simp only [Matrix.norm_def,Matrix.sub_apply]
  exact measurable_const.min (h.norm.pow_const 2)

theorem measure_ginibreWishartClippedDeviationSq_gt_le (hW : 0<W) {t : ℝ} (ht : 0<t) :
    ginibreScaledWishartLaw (W:ℝ) W k {R : M | t<ginibreWishartClippedDeviationSq R}≤
      ENNReal.ofReal (4*(k:ℝ)^2*Real.exp (-(W:ℝ)*t/64)) := by
  by_cases h : t<1
  · let u := Real.sqrt t/4
    have hu : 0<u := div_pos (Real.sqrt_pos.mpr ht) (by norm_num)
    have hu₁ : u<1 := by
      have hS := (Real.sqrt_lt_sqrt ht.le h).trans_eq Real.sqrt_one
      unfold u
      linarith only [hS]
    have hSub : {R : M | t<ginibreWishartClippedDeviationSq R}⊆{R : M | 4*u≤‖R-(1:M)‖} := by
      intro R hR
      have he : t<‖R-(1:M)‖^2 :=
        (show t<ginibreWishartClippedDeviationSq R from hR).trans_le (min_le_right _ _)
      change 4*u≤‖R-(1:M)‖
      rw [show 4*u=Real.sqrt t by unfold u; ring]
      exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,he.le⟩)
    refine (measure_mono hSub).trans ((measure_ginibreWishart_matrix_far_le W hW hu hu₁).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hRate := mul_le_mul_of_nonneg_right (sq_div_four_le_ginibreWishartTwoSidedRate hu.le hu₁)
      (Nat.cast_nonneg (α:=ℝ) W)
    have hSq : u^2/4=t/64 := by
      unfold u
      rw [div_pow,Real.sq_sqrt ht.le]
      ring
    rw [hSq] at hRate
    linarith only [hRate]
  · have he : {R : M | t<ginibreWishartClippedDeviationSq R}=∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun R hR ↦ h
        ((show t<ginibreWishartClippedDeviationSq R from hR).trans_le (min_le_left _ _))
    simp [he]

end NHBandPoisson
