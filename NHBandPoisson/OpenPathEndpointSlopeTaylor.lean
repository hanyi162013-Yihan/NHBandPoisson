module

public import NHBandPoisson.OpenPathFlatEndpointEnergy
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The exact linearization of the boundary slope leaves a quadratic
error even at the ends of the open path. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

def openPathEndpointSlope (q u : ℝ) : ℝ :=
  Real.exp u * ratioEnergySlope q (1 + Real.exp u)

theorem exists_openPathEndpointSlope_taylor (q : ℝ) :
    ∃ C > (0 : ℝ), ∀ u : ℝ, |u| ≤ 1 →
      |openPathEndpointSlope q u - (2 - 3 * q) / 4 - u / 4| ≤ C * u ^ 2 := by
  let f := openPathEndpointSlope q
  let D (u : ℝ) := 1 + Real.exp u
  have hD : ContDiff ℝ 2 D := by unfold D; fun_prop
  have hD₀ (u : ℝ) : D u ≠ 0 := by unfold D; positivity
  have hD₂ (u : ℝ) : D u ^ 2 ≠ 0 := pow_ne_zero _ (hD₀ u)
  have hF : ContDiff ℝ 2 f :=
    Real.contDiff_exp.mul ((contDiff_const.div hD hD₀).sub (contDiff_const.div (hD.pow 2) hD₂))
  have hf (u : ℝ) : HasDerivAt (openPathEndpointEnergy q 1) (f u) u := by
    have h := hasDerivAt_openPathEndpointEnergy q 1 u
    simpa only [f, openPathEndpointSlope, mul_one, mul_comm (ratioEnergySlope q (1 + Real.exp u))] using h
  have hEq : deriv (openPathEndpointEnergy q 1) = f := funext fun u ↦ (hf u).deriv
  have h₀ : f 0 = (2 - 3 * q) / 4 := by
    rw [← hEq, (hasDerivAt_openPathEndpointEnergy_at_flat q 1).deriv, mul_one]
  have h₁ : deriv f 0 = 1 / 4 := by
    rw [← hEq, (hasDerivAt_deriv_openPathEndpointEnergy_at_flat q 1).deriv, one_pow]
  have hFD : ContDiff ℝ 1 (deriv f) := hF.deriv'
  have hB : Continuous (fun u ↦ |deriv (deriv f) u|) := (hFD.continuous_deriv (by norm_num)).abs
  let U := Icc (-1 : ℝ) 1
  obtain ⟨B, hB'⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hB.continuousOn
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro u hu
  let R := |u|
  let S := Icc (-R) R
  have hR : 0 ≤ R := abs_nonneg _
  have hS₀ : (0 : ℝ) ∈ S := ⟨neg_nonpos.mpr hR, hR⟩
  have hSu : u ∈ S := abs_le.mp le_rfl
  have hFDb (v : ℝ) (hv : v ∈ S) : ‖deriv (deriv f) v‖ ≤ C := by
    have hv' : v ∈ U := abs_le.mp ((abs_le.mpr hv).trans hu)
    rw [Real.norm_eq_abs]
    exact (hB' (mem_image_of_mem _ hv')).trans (le_max_left _ _)
  have hSlope (v : ℝ) (hv : v ∈ S) : |deriv f v - 1 / 4| ≤ C * R := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hFD.differentiable (by norm_num) x)
      hFDb (convex_Icc _ _) hS₀ hv
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h₁, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hv) hC.le)
  let g (v : ℝ) := f v - v / 4
  have hG (v : ℝ) : HasDerivAt g (deriv f v - 1 / 4) v :=
    ((hF.differentiable (by norm_num) v).hasDerivAt).fun_sub ((hasDerivAt_id v).div_const 4)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun v _ ↦ (hG v).differentiableAt)
    (fun v hv ↦ by rw [(hG v).deriv, Real.norm_eq_abs]; exact hSlope v hv)
    (convex_Icc _ _) hS₀ hSu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
  have hg : g u - g 0 = f u - (2 - 3 * q) / 4 - u / 4 := by unfold g; rw [h₀]; ring
  rw [hg] at h
  exact h.trans_eq (by unfold R; rw [mul_assoc, ← pow_two, sq_abs])

end NHBandPoisson
