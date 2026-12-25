module

public import NHBandPoisson.RealDensityTotalVariation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Centered real Gaussian measures depend continuously in total
variation on their variance at every positive variance. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_tvDist_gaussianReal_zero_of_variance_tendsto
    {V : ℕ → ℝ} {v : ℝ} (hV₀ : ∀ n, 0 < V n) (hv : 0 < v)
    (hV : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun n ↦ tvDist (gaussianReal 0 (V n).toNNReal) (gaussianReal 0 v.toNNReal))
      atTop (𝓝 0) := by
  let f (a : ℝ) := gaussianPDFReal 0 a.toNNReal
  let B (x : ℝ) := (Real.sqrt (Real.pi*v))⁻¹*Real.exp (-(x^2)/(4*v))
  have hPdf (a : ℝ) (ha : 0 < a) (x : ℝ) :
      f a x = (Real.sqrt (2*Real.pi*a))⁻¹*Real.exp (-(x^2)/(2*a)) := by
    simp only [f,gaussianPDFReal,Real.coe_toNNReal _ ha.le,sub_zero]
  have hB : Integrable B := by
    have hI := integrable_exp_neg_mul_sq (show 0 < (4*v)⁻¹ by positivity)
    have hEq (x : ℝ) : -(x^2)/(4*v) = -(4*v)⁻¹*x^2 := by ring
    exact (hI.const_mul (Real.sqrt (Real.pi*v))⁻¹).congr (ae_of_all _ fun x ↦ by simp [B,hEq])
  have hDom (a : ℝ) (ha₁ : v/2 ≤ a) (ha₂ : a ≤ 2*v) (x : ℝ) : f a x ≤ B x := by
    have ha : 0 < a := (half_pos hv).trans_le ha₁
    rw [hPdf a ha]
    have h₁ : (Real.sqrt (2*Real.pi*a))⁻¹ ≤ (Real.sqrt (Real.pi*v))⁻¹ := by
      apply inv_anti₀ (by positivity [Real.pi_pos])
      apply Real.sqrt_le_sqrt
      nlinarith only [mul_le_mul_of_nonneg_left ha₁ (by positivity : 0 ≤ 2*Real.pi)]
    have h₂ : Real.exp (-(x^2)/(2*a)) ≤ Real.exp (-(x^2)/(4*v)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div,neg_div,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith only [ha₂])
    exact mul_le_mul h₁ h₂ (Real.exp_nonneg _) (by positivity)
  have hB' : ∀ᶠ n in atTop, v/2 ≤ V n ∧ V n ≤ 2*v :=
    (hV.eventually (Ioo_mem_nhds (half_lt_self hv) (by linarith only [hv] : v < 2*v))).mono
      fun _ h ↦ ⟨h.1.le,h.2.le⟩
  have hPoint (x : ℝ) : Tendsto (fun n ↦ f (V n) x) atTop (𝓝 (f v x)) := by
    rw [hPdf v hv]
    simp_rw [hPdf (V _) (hV₀ _) x]
    have hA := (Real.continuous_sqrt.tendsto _).comp (hV.const_mul (2*Real.pi))
    have hP := hA.inv₀ (by positivity : Real.sqrt (2*Real.pi*v) ≠ 0)
    have hX := (tendsto_const_nhds (x := -(x^2))).div (hV.const_mul (2:ℝ)) (by positivity)
    exact hP.mul ((Real.continuous_exp.tendsto _).comp hX)
  let D (n : ℕ) (x : ℝ) := |f (V n) x-f v x|
  have hDI (n : ℕ) : Measurable (D n) :=
    continuous_abs.measurable.comp ((measurable_gaussianPDFReal 0 (V n).toNNReal).sub
      (measurable_gaussianPDFReal 0 v.toNNReal))
  have hDB : ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure ℝ), ‖D n x‖ ≤ 2*B x := by
    filter_upwards [hB'] with n hn
    exact ae_of_all _ fun x ↦ by
      change ‖|f (V n) x-f v x|‖ ≤ _
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact (add_le_add (hDom (V n) hn.1 hn.2 x)
        (hDom v (by linarith only [hv]) (by linarith only [hv]) x)).trans_eq (by ring)
  have hDP (x : ℝ) : Tendsto (fun n ↦ D n x) atTop (𝓝 0) := by
    simpa only [D,Pi.sub_apply,sub_self,abs_zero] using
      ((hPoint x).sub (tendsto_const_nhds (x := f v x))).abs
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (fun x ↦ 2*B x)
    (Eventually.of_forall fun n ↦ (hDI n).aestronglyMeasurable) hDB
    (hB.const_mul _) (ae_of_all _ hDP)
  simp only [integral_zero] at h
  refine h.congr fun n ↦ ?_
  have hNe (a : ℝ) (ha : 0 < a) : a.toNNReal ≠ 0 := by
    simp only [ne_eq,Real.toNNReal_eq_zero,not_le]; exact ha
  exact (tvDist_eq_integral_abs_sub_of_withDensity_real
    (measurable_gaussianPDFReal _ _) (measurable_gaussianPDFReal _ _)
    (gaussianPDFReal_nonneg _ _) (gaussianPDFReal_nonneg _ _)
    (gaussianReal_of_var_ne_zero _ (hNe _ (hV₀ n))) (gaussianReal_of_var_ne_zero _ (hNe _ hv))).symm

end NHBandPoisson
