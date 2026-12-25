module

public import NHBandPoisson.FiniteGinibreWindowLaw
public import NHBandPoisson.GinibreWindowVariationLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fixed-order convergence and a total variation Cauchy bound on bounded windows. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson

private theorem continuous_abs_finiteGinibreDensity_sub (N k : ℕ) :
    Continuous (fun x : Fin k → ℂ ↦ |finiteGinibreDensity N x - ginibreFactorialDensity x|) :=
  ((continuous_finiteGinibreDensity N k).sub (continuous_ginibreFactorialDensity k)).abs

private theorem abs_finiteGinibreDensity_sub_le (N k : ℕ) (x : Fin k → ℂ) :
    |finiteGinibreDensity N x - ginibreFactorialDensity x| ≤ (Real.pi⁻¹)^k := by
  apply abs_le.mpr
  constructor
  · linarith only [finiteGinibreDensity_nonneg N x,ginibreFactorialDensity_le x]
  · linarith only [ginibreFactorialDensity_nonneg x,finiteGinibreDensity_le N x]

theorem tendsto_integral_abs_finiteGinibreDensity_sub (σ : Measure ℂ)
    [IsFiniteMeasure σ] (k : ℕ) :
    Tendsto (fun N ↦ ∫ x, |finiteGinibreDensity N x - ginibreFactorialDensity x|
      ∂windowTupleMeasure σ k) atTop (𝓝 0) := by
  let ψ := windowTupleMeasure σ k
  let _ : IsFiniteMeasure ψ := inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _ : Fin k ↦ σ)))
  let F (N : ℕ) (x : Fin k → ℂ) := |finiteGinibreDensity N x - ginibreFactorialDensity x|
  have hM (N : ℕ) : AEStronglyMeasurable (F N) ψ :=
    (continuous_abs_finiteGinibreDensity_sub N k).measurable.aestronglyMeasurable
  have hB (N : ℕ) (x : Fin k → ℂ) : ‖F N x‖ ≤ (Real.pi⁻¹)^k := by
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_finiteGinibreDensity_sub_le N k x
  have hL (x : Fin k → ℂ) : Tendsto (fun N ↦ F N x) atTop (𝓝 (0 : ℝ)) := by
    simpa only [F,sub_self,abs_zero] using ((tendsto_finiteGinibreDensity x).sub_const
      (ginibreFactorialDensity x)).abs
  have h := tendsto_integral_of_dominated_convergence (μ := ψ) (f := fun _ ↦ (0 : ℝ))
    (fun _ ↦ (Real.pi⁻¹)^k) hM (integrable_const _)
    (fun N ↦ Eventually.of_forall (hB N)) (Eventually.of_forall hL)
  simpa only [F,ψ,integral_zero] using h

theorem integral_finiteGinibreDensity_le (σ : Measure ℂ) [IsFiniteMeasure σ] (N k : ℕ) :
    (∫ x, finiteGinibreDensity N x ∂windowTupleMeasure σ k) ≤
      (σ.real univ / Real.pi)^k := by
  let ψ := windowTupleMeasure σ k
  let _ : IsFiniteMeasure ψ := inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _ : Fin k ↦ σ)))
  have hMass : ψ.real univ = (σ.real univ)^k := by
    simp [ψ,windowTupleMeasure,measureReal_def,Measure.pi_univ,ENNReal.toReal_pow]
  calc
    _ ≤ ∫ _ : Fin k → ℂ, (Real.pi⁻¹)^k ∂ψ :=
      integral_mono_of_nonneg (Eventually.of_forall (finiteGinibreDensity_nonneg N))
        (integrable_const _) (Eventually.of_forall (finiteGinibreDensity_le N))
    _ = _ := by rw [integral_const,hMass,smul_eq_mul,← mul_pow,div_eq_mul_inv]

theorem tendsto_finiteGinibre_thinningDefect (σ : Measure ℂ) [IsFiniteMeasure σ] (j : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ factorialThinningDefect σ
      (fun _ ↦ finiteGinibreDensity p.1) (fun _ ↦ finiteGinibreDensity p.2) j)
      (atTop ×ˢ atTop) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa only [factorialThinningDefect,ite_true] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ × ℕ ↦ (0 : ℝ)) (atTop ×ˢ atTop) (𝓝 0))
  let r (N : ℕ) (x : Fin j → ℂ) := finiteGinibreDensity N x
  let g (x : Fin j → ℂ) := ginibreFactorialDensity x
  let ψ := windowTupleMeasure σ j
  let _ : IsFiniteMeasure ψ := inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _ : Fin j ↦ σ)))
  have hI (N : ℕ) : Integrable (fun x ↦ |r N x - g x|) ψ := by
    apply Integrable.of_bound
      (continuous_abs_finiteGinibreDensity_sub N j).measurable.aestronglyMeasurable
      ((Real.pi⁻¹)^j)
    filter_upwards with x
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_finiteGinibreDensity_sub_le N j x
  have h (p : ℕ × ℕ) :
      0 ≤ ∫ x, |r p.1 x-r p.2 x| ∂ψ := integral_nonneg (fun _ ↦ abs_nonneg _)
  have hB (p : ℕ × ℕ) : (∫ x, |r p.1 x-r p.2 x| ∂ψ) ≤
      (∫ x, |r p.1 x-g x| ∂ψ) + (∫ x, |r p.2 x-g x| ∂ψ) := by
    rw [← integral_add (hI _) (hI _)]
    apply integral_mono_of_nonneg (Eventually.of_forall fun x ↦ abs_nonneg _)
      ((hI _).add (hI _))
    refine Eventually.of_forall fun x ↦ ?_
    change |r p.1 x-r p.2 x| ≤ |r p.1 x-g x| + |r p.2 x-g x|
    simpa only [abs_sub_comm (g x) (r p.2 x)] using abs_sub_le (r p.1 x) (g x) (r p.2 x)
  have hL := tendsto_integral_abs_finiteGinibreDensity_sub σ j
  have hT : Tendsto (fun p : ℕ × ℕ ↦ ∫ x, |r p.1 x-r p.2 x| ∂ψ) (atTop ×ˢ atTop) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun p : ℕ × ℕ ↦ (∫ x, |r p.1 x-g x| ∂ψ) + ∫ x, |r p.2 x-g x| ∂ψ)
        (atTop ×ˢ atTop) (𝓝 0) by
          simpa only [zero_add,Function.comp_def] using
            (hL.comp tendsto_fst).add (hL.comp tendsto_snd)) h hB
  simpa only [factorialThinningDefect,ite_eq_right hj.ne',mul_zero,zero_div,r,ψ] using
    (hT.const_mul (2^(j-1))).div_const (j.factorial : ℝ)

theorem eventually_finiteGinibreWindowTests_cauchy {B : Set ℂ} (hB : MeasurableSet B)
    (hFinite : (volume : Measure ℂ) B ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, ∀ f : PlanarVagueMeasure → ℝ, Measurable f →
      (∀ q, 0 ≤ f q ∧ f q ≤ 1) →
      |(∫ q, f (FinitePlanarPoisson.configuration q) ∂finiteGinibreWindowStateLaw p.1 B) -
        (∫ q, f (FinitePlanarPoisson.configuration q) ∂finiteGinibreWindowStateLaw p.2 B)| < ε := by
  let σ := (volume : Measure ℂ).restrict B
  let _ : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr hFinite
  let _ (N : ℕ) : IsProbabilityMeasure (finiteGinibreWindowStateLaw N B) :=
    isProbabilityMeasure_finiteGinibreWindowStateLaw N hB
  have hTail : ∀ᶠ m : ℕ in atTop,
      (2 * (σ.real univ / Real.pi))^m / (m.factorial : ℝ) < ε/2 :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * (σ.real univ / Real.pi))).eventually
      (gt_mem_nhds (half_pos hε))
  obtain ⟨m,hm,htail⟩ := ((eventually_gt_atTop (0:ℕ)).and hTail).exists
  let F (p : ℕ × ℕ) :=
    ∑ j ∈ Finset.range (m+1), factorialThinningDefect σ
      (fun _ ↦ finiteGinibreDensity p.1) (fun _ ↦ finiteGinibreDensity p.2) j
  have hF : Tendsto F (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [F,Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (m+1))
        (fun j _ ↦ tendsto_finiteGinibre_thinningDefect σ j)
  filter_upwards [hF.eventually (gt_mem_nhds (half_pos hε))] with p hp f hf hf₀
  have hReference :
      2^m * (∫ x, finiteGinibreDensity p.2 x ∂windowTupleMeasure σ m) / m.factorial < ε/2 := by
    rw [mul_pow] at htail
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (integral_finiteGinibreDensity_le σ p.2 m) (by positivity))
      (by positivity)).trans_lt htail
  have h := abs_integral_configuration_sub_le_factorialThinning
    (fun j _ _ ↦ finiteGinibreWindowStateLaw_hasWindowFactorialDensityAt p.1 j hB)
    (fun j _ _ ↦ finiteGinibreWindowStateLaw_hasWindowFactorialDensityAt p.2 j hB)
    hm hf hf₀
  change F p < ε/2 at hp
  exact h.trans_lt (by linarith only [hp,hReference])

end NHBandPoisson
