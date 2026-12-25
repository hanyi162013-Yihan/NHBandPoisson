module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Convex

/-! A Lipschitz derivative gives a uniform quadratic error
for replacing a translation by its linear term. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_shift_sub_fderiv_le {f : E → F} (hf : Differentiable ℝ f)
    {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖)
    (x u : E) :
    ‖f (x + u) - f x - fderiv ℝ f x u‖ ≤ K * ‖u‖ ^ 2 := by
  let S := Metric.closedBall x ‖u‖
  have hX : x ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
  have hU : x + u ∈ S := by
    unfold S
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hL (z : E) (hz : z ∈ S) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * ‖u‖ := by
    have h : ‖z - x‖ ≤ ‖u‖ := by simpa only [S, Metric.mem_closedBall, dist_eq_norm] using hz
    exact (hD z x).trans (mul_le_mul_of_nonneg_left h hK)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (fun z _ ↦ hf z) hL
    (convex_closedBall _ _) hX hU
  simpa only [add_sub_cancel_left, pow_two, mul_assoc] using h

theorem norm_shift_smul_sub_smul_shift_le {f : E → F} (hf : Differentiable ℝ f)
    {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖)
    (x u : E) (t : ℝ) :
    ‖f (x + t • u) - f x - t • (f (x + u) - f x)‖ ≤
      K * (t ^ 2 + |t|) * ‖u‖ ^ 2 := by
  have hA := norm_shift_sub_fderiv_le hf hK hD x (t • u)
  have hB := norm_shift_sub_fderiv_le hf hK hD x u
  let R₁ := f (x + t • u) - f x - (fderiv ℝ f x) (t • u)
  let R₂ := f (x + u) - f x - (fderiv ℝ f x) u
  have hE : f (x + t • u) - f x - t • (f (x + u) - f x) = R₁ - t • R₂ := by
    unfold R₁ R₂
    simp only [map_smul, smul_sub]
    abel
  rw [hE]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h₁ : ‖R₁‖ ≤ K * (|t| * ‖u‖) ^ 2 := by
    simpa only [R₁, norm_smul, Real.norm_eq_abs] using hA
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left hB (abs_nonneg _))).trans_eq ?_
  rw [mul_pow, sq_abs]
  ring

end NHBandPoisson
