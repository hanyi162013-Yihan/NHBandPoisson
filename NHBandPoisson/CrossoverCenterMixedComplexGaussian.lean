module

public import NHBandPoisson.CrossoverCenterMixedGaussianProduct

/-! Complex coefficients in the mixed contraction reduce to the same
conditional Gaussian estimates on the real and imaginary parts. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J]

def crossoverCenterMixedComplexGaussianLag (a : I→ℂ) (p : I→Equiv.Perm J)
    (W : ℝ) (x y : J→ℝ) : ℂ :=
  (∑ j : J, (∑ i, a i*(x (p i j):ℂ))*(y j:ℂ))/(Real.sqrt W:ℂ)

theorem re_crossoverCenterMixedComplexGaussianLag (a : I→ℂ) (p : I→Equiv.Perm J)
    (W : ℝ) (x y : J→ℝ) :
    (crossoverCenterMixedComplexGaussianLag a p W x y).re =
      crossoverCenterMixedGaussianLag (fun i ↦ (a i).re) p W x y := by
  unfold crossoverCenterMixedComplexGaussianLag crossoverCenterMixedGaussianLag
  rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.re_sum,Complex.mul_re,
    div_eq_mul_inv]

theorem im_crossoverCenterMixedComplexGaussianLag (a : I→ℂ) (p : I→Equiv.Perm J)
    (W : ℝ) (x y : J→ℝ) :
    (crossoverCenterMixedComplexGaussianLag a p W x y).im =
      crossoverCenterMixedGaussianLag (fun i ↦ (a i).im) p W x y := by
  unfold crossoverCenterMixedComplexGaussianLag crossoverCenterMixedGaussianLag
  rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,Complex.im_sum,Complex.mul_im,
    div_eq_mul_inv]

set_option maxHeartbeats 6500000 in
theorem tendsto_measureReal_crossoverCenterMixedComplexGaussianLag_norm_gt
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    (ν : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)]
    (a : ∀ n, I n → ℂ) (p : ∀ n, I n → Equiv.Perm (J n))
    (W : ℕ → ℝ) (hW : Tendsto W atTop atTop)
    (y : ∀ n, Ω n → J n → ℝ) (hy : ∀ n, Measurable (y n))
    {A B : ℝ} (hCoeff : ∀ᶠ n in atTop, (∑ i, ‖a n i‖)≤A)
    (hEnergy : ∀ᶠ n in atTop, Integrable (fun ω ↦ ∑ j, (y n ω j)^2) (ν n) ∧
      (∫ ω, ∑ j, (y n ω j)^2 ∂ν n)≤B) {ε : ℝ} (hε : 0<ε) :
    let γ n := Measure.pi (fun _ : J n ↦ gaussianReal 0 1)
    Tendsto (fun n ↦ ((ν n).prod (γ n)).real
      {x | ε < ‖crossoverCenterMixedComplexGaussianLag (a n) (p n) (W n) x.2 (y n x.1)‖})
      atTop (𝓝 0) := by
  intro γ
  let μ n := (ν n).prod (γ n)
  let Q n (x : Ω n × (J n→ℝ)) := crossoverCenterMixedComplexGaussianLag (a n) (p n) (W n) x.2 (y n x.1)
  have hRe : ∀ᶠ n in atTop, (∑ i, |(a n i).re|)≤A := by
    filter_upwards [hCoeff] with n hn
    exact (Finset.sum_le_sum (fun i _ ↦ Complex.abs_re_le_norm (a n i))).trans hn
  have hIm : ∀ᶠ n in atTop, (∑ i, |(a n i).im|)≤A := by
    filter_upwards [hCoeff] with n hn
    exact (Finset.sum_le_sum (fun i _ ↦ Complex.abs_im_le_norm (a n i))).trans hn
  have h₁ : Tendsto (fun n ↦ (μ n).real {x | ε/2 < |(Q n x).re|}) atTop (𝓝 0) := by
    simpa only [μ,Q,re_crossoverCenterMixedComplexGaussianLag] using
      tendsto_measureReal_crossoverCenterMixedGaussianLag_abs_gt ν (fun n i ↦ (a n i).re) p W hW y hy
        hRe hEnergy (half_pos hε)
  have h₂ : Tendsto (fun n ↦ (μ n).real {x | ε/2 < |(Q n x).im|}) atTop (𝓝 0) := by
    simpa only [μ,Q,im_crossoverCenterMixedComplexGaussianLag] using
      tendsto_measureReal_crossoverCenterMixedGaussianLag_abs_gt ν (fun n i ↦ (a n i).im) p W hW y hy
        hIm hEnergy (half_pos hε)
  have hSum := h₁.add h₂
  simp only [add_zero] at hSum
  change Tendsto (fun n ↦ (μ n).real {x | ε<‖Q n x‖}) atTop (𝓝 0)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hSum
  refine (measureReal_mono (s₂:={x | ε/2 < |(Q n x).re|}∪{x | ε/2 < |(Q n x).im|}) ?_
    (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro x hx
  by_contra! hOut
  have hb := Complex.norm_le_abs_re_add_abs_im (Q n x)
  have hRe' : |(Q n x).re|≤ε/2 := le_of_not_gt fun hr ↦ hOut (Or.inl hr)
  have hIm' : |(Q n x).im|≤ε/2 := le_of_not_gt fun hi ↦ hOut (Or.inr hi)
  exact (show ε<‖Q n x‖ from hx).not_ge (hb.trans ((add_le_add hRe' hIm').trans_eq (add_halves _)))

end NHBandPoisson
