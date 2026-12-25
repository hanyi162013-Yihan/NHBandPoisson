module

public import NHBandPoisson.CrossoverRankTwoPinLimit

/-! Four real observations of a circular Gaussian cost determine its
constant, two linear terms and precision. On the open set of positive
precisions the unnormalized densities vary in exponentially weighted L¹. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology

namespace NHBandPoisson

local notation "V" => Fin 4 → ℝ

def crossoverSchurPinProbe : Fin 4 → ℂ := ![0,1,-1,Complex.I]

def crossoverSchurPinCoefficients (v : V) : V :=
  let p := (v 1+v 2)/2-v 0
  ![v 0, (v 1-v 2)/2, v 3-v 0-p, p]

def crossoverSchurPinForm (c : V) (u : ℂ) : ℝ :=
  c 0+c 1*u.re+c 2*u.im+c 3*Complex.normSq u

theorem continuous_crossoverSchurPinCoefficients : Continuous crossoverSchurPinCoefficients := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [crossoverSchurPinCoefficients] <;> fun_prop

theorem crossoverSchurPinForm_of_square (E : ℂ → ℝ) (C p : ℝ) (d : ℂ)
    (he : ∀ u, E u = C + p*Complex.normSq (u+d)) (u : ℂ) :
    crossoverSchurPinForm (crossoverSchurPinCoefficients (E ∘ crossoverSchurPinProbe)) u = E u ∧
      crossoverSchurPinCoefficients (E ∘ crossoverSchurPinProbe) 3 = p := by
  simp [crossoverSchurPinForm,crossoverSchurPinCoefficients,crossoverSchurPinProbe,
    he,Complex.normSq_apply]
  constructor <;> ring

theorem crossoverSchurPinForm_gaussian_majorant {p B : ℝ} (hp : 0 < p) (L : ℝ) (c : V)
    (h : ∀ i, |c i| ≤ B) (hprec : p ≤ c 3) (u : ℂ) :
    Real.exp (L*‖u‖) * Real.exp (-crossoverSchurPinForm c u) ≤
      Real.exp (B+(L+2*B)^2/(2*p)) * Real.exp (-(p/2*‖u‖^2)) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0)
  have h₀ := (abs_le.mp (h 0)).1
  have h₁ : -(B*‖u‖) ≤ c 1 * u.re := (abs_le.mp (by
    rw [abs_mul]
    exact mul_le_mul (h 1) (Complex.abs_re_le_norm _) (abs_nonneg _) hB :
      |c 1 * u.re| ≤ B*‖u‖)).1
  have h₂ : -(B*‖u‖) ≤ c 2 * u.im := (abs_le.mp (by
    rw [abs_mul]
    exact mul_le_mul (h 2) (Complex.abs_im_le_norm _) (abs_nonneg _) hB :
      |c 2 * u.im| ≤ B*‖u‖)).1
  have h₃ := mul_le_mul_of_nonneg_right hprec (sq_nonneg ‖u‖)
  have hy : (L+2*B)*‖u‖ - p/2*‖u‖^2 ≤ (L+2*B)^2/(2*p) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [sq_nonneg (p*‖u‖-(L+2*B))]
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold crossoverSchurPinForm
  rw [Complex.normSq_eq_norm_sq]
  linarith only [h₀,h₁,h₂,h₃,hy]

/-- Both Gaussian costs can vary. Convergence of the four coefficients
to a common nondegenerate form gives full-plane L¹ convergence with
any fixed weight exp(L |u|). -/
theorem tendsto_integral_exp_norm_mul_abs_crossoverSchurPinForm
    (a b : ℕ → V) (c : V) (ha : Tendsto a atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 c))
    (hc : 0 < c 3) (L : ℝ) :
    Tendsto (fun n ↦ ∫ u : ℂ, Real.exp (L*‖u‖) *
      |Real.exp (-crossoverSchurPinForm (a n) u) - Real.exp (-crossoverSchurPinForm (b n) u)|)
        atTop (𝓝 0) := by
  let p := c 3/2
  have hp : 0 < p := half_pos hc
  let B := ‖c‖ + 1
  let M := Real.exp (B+(L+2*B)^2/(2*p))
  let g (u : ℂ) := Real.exp (-(p/2*‖u‖^2))
  have hIntegrable : Integrable g := by
    by_contra h
    exact (div_pos Real.pi_pos (half_pos hp)).ne ((integral_undef h).symm.trans
      (integral_complex_exp_neg_mul_norm_sq (half_pos hp)))
  have bound (f : ℕ → V) (hf : Tendsto f atTop (𝓝 c)) :
      ∀ᶠ n in atTop, (∀ i, |f n i| ≤ B) ∧ p ≤ f n 3 := by
    have hF := (tendsto_pi_nhds.mp hf) 3
    filter_upwards [hf.norm.eventually_le_const (lt_add_of_pos_right _ zero_lt_one),
      hF.eventually_const_le (half_lt_self hc)] with n hn hi
    refine ⟨fun i ↦ ?_,hi⟩
    exact (norm_le_pi_norm (f n) i).trans hn
  have hForm (f : ℕ → V) (hf : Tendsto f atTop (𝓝 c)) (u : ℂ) :
      Tendsto (fun n ↦ crossoverSchurPinForm (f n) u) atTop (𝓝 (crossoverSchurPinForm c u)) := by
    have h' := tendsto_pi_nhds.mp hf
    exact (((h' 0).add ((h' 1).mul_const u.re)).add ((h' 2).mul_const u.im)).add ((h' 3).mul_const _)
  have hD := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℂ))
    (fun u ↦ (2*M)*g u) (F := fun n u ↦ Real.exp (L*‖u‖) *
      |Real.exp (-crossoverSchurPinForm (a n) u) - Real.exp (-crossoverSchurPinForm (b n) u)|)
    (f := fun _ ↦ (0:ℝ)) (Eventually.of_forall fun n ↦ by
      apply Continuous.aestronglyMeasurable
      unfold crossoverSchurPinForm
      fun_prop) (by
      filter_upwards [bound a ha,bound b hb] with n han hbn
      refine ae_of_all _ fun u ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))]
      have h₁ := crossoverSchurPinForm_gaussian_majorant hp L (a n) han.1 han.2 u
      have h₂ := crossoverSchurPinForm_gaussian_majorant hp L (b n) hbn.1 hbn.2 u
      have ht := abs_sub (Real.exp (-crossoverSchurPinForm (a n) u)) (Real.exp (-crossoverSchurPinForm (b n) u))
      rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)] at ht
      have hh := mul_le_mul_of_nonneg_left ht (Real.exp_nonneg (L*‖u‖))
      rw [mul_add] at hh
      dsimp [M,g]
      linarith only [hh,h₁,h₂]) (hIntegrable.const_mul _) (ae_of_all _ fun u ↦ by
        have h₁ := Real.continuous_exp.continuousAt.tendsto.comp (hForm a ha u).neg
        have h₂ := Real.continuous_exp.continuousAt.tendsto.comp (hForm b hb u).neg
        simpa only [Function.comp_def,sub_self,abs_zero,mul_zero] using
          ((h₁.sub h₂).abs.const_mul (Real.exp (L*‖u‖))))
  simpa only [integral_zero] using hD

/-- The comparison is uniform when the reference observation vector
ranges over a compact family of nondegenerate costs. -/
theorem exists_crossoverSchurPinFourValues_radius (K : Set V) (hK : IsCompact K)
    (hP : ∀ k ∈ K, 0 < crossoverSchurPinCoefficients k 3) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ a b : V, b ∈ K → dist a b ≤ r →
      (∫ u : ℂ, Real.exp (L*‖u‖) *
        |Real.exp (-crossoverSchurPinForm (crossoverSchurPinCoefficients a) u) -
         Real.exp (-crossoverSchurPinForm (crossoverSchurPinCoefficients b) u)|) ≤ ε := by
  by_contra! h
  let r (n : ℕ) : ℝ := 1/(n+1)
  have hr n : 0 < r n := by dsimp [r]; positivity
  choose a b hb hd hbad using fun n ↦ h (r n) (hr n)
  obtain ⟨c,hc,φ,hφ,hb'⟩ := hK.tendsto_subseq hb
  have hdist : Tendsto (fun n ↦ dist (a (φ n)) (b (φ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hd (φ n))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have ha' : Tendsto (a ∘ φ) atTop (𝓝 c) := tendsto_of_tendsto_of_dist hb' (by simpa only [Function.comp_apply,dist_comm] using hdist)
  have hlim := tendsto_integral_exp_norm_mul_abs_crossoverSchurPinForm _ _ _
    (continuous_crossoverSchurPinCoefficients.continuousAt.tendsto.comp ha')
    (continuous_crossoverSchurPinCoefficients.continuousAt.tendsto.comp hb') (hP c hc) L
  obtain ⟨n,hn⟩ := (hlim.eventually_le_const hε).exists
  exact (hbad (φ n)).not_ge hn

end NHBandPoisson
