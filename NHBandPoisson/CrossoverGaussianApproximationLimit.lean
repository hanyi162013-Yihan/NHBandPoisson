module

public import NHBandPoisson.CharacteristicFunctionL2Comparison
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Sequences

/-! A vanishing mean-square approximation by Gaussian weak limits
with bounded variances yields a Gaussian weak limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory NNReal

namespace NHBandPoisson

theorem exists_tendstoInDistribution_gaussian_of_L2_approximations
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → ℝ) (Y : ℕ → ∀ n, Ω n → ℝ)
    (hX : ∀ n, MemLp (X n) 2 (μ n)) (hY : ∀ k n, MemLp (Y k n) 2 (μ n))
    (v : ℕ → ℝ≥0) (B : ℝ≥0) (hv : ∀ k, v k≤B)
    (hG : ∀ k, TendstoInDistribution (Y k) atTop (id : ℝ → ℝ) μ (gaussianReal 0 (v k)))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hApprox : ∀ k, ∀ᶠ n in atTop, (∫ x, (X n x-Y k n x)^2 ∂μ n)≤δ k) :
    ∃ σ : ℝ≥0, σ≤B ∧ TendstoInDistribution X atTop (id : ℝ → ℝ) μ (gaussianReal 0 σ) := by
  obtain ⟨σ,hσ,φ,hφ,hvφ⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := B)).tendsto_subseq
    (fun k ↦ ⟨by positivity,hv k⟩ : ∀ k, v k ∈ Icc 0 B)
  refine ⟨σ,hσ.2,TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (hX n).aemeasurable) measurable_id.aemeasurable ?_⟩
  intro t
  simp only [Measure.map_id]
  let C (w : ℝ≥0) := charFun (gaussianReal 0 w) t
  have hC : Continuous C := by
    unfold C
    simp_rw [charFun_gaussianReal]
    fun_prop
  have hCφ : Tendsto (fun j ↦ C (v (φ j))) atTop (𝓝 (C σ)) :=
    hC.continuousAt.tendsto.comp hvφ
  have hD : Tendsto (fun j ↦ 2 * |t| * Real.sqrt (δ (φ j))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using
      (((Real.continuous_sqrt.tendsto 0).comp (hδ.comp hφ.tendsto_atTop)).const_mul (2 * |t|))
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hε' : 0<ε/3 := by positivity
  obtain ⟨j,hjC,hjD⟩ :=
    ((Metric.tendsto_nhds.mp hCφ (ε/3) hε').and
      (Metric.tendsto_nhds.mp hD (ε/3) hε')).exists
  have hA : Tendsto (fun n ↦ charFun ((μ n).map (Y (φ j) n)) t) atTop (𝓝 (C (v (φ j)))) := by
    simpa only [Measure.map_id] using (hG (φ j)).tendsto_charFun t
  filter_upwards [hApprox (φ j),Metric.tendsto_nhds.mp hA (ε/3) hε'] with n hn hAn
  have hDist :
      dist (charFun ((μ n).map (X n)) t) (charFun ((μ n).map (Y (φ j) n)) t)
        ≤ 2 * |t| * Real.sqrt (δ (φ j)) := by
    rw [dist_eq_norm]
    exact (norm_charFun_map_sub_le_sqrt_integral_sq_sub (hX n) (hY (φ j) n) t).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (by positivity))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hjD
  have h₁ := dist_triangle (charFun ((μ n).map (X n)) t)
    (charFun ((μ n).map (Y (φ j) n)) t) (C σ)
  have h₂ := dist_triangle (charFun ((μ n).map (Y (φ j) n)) t) (C (v (φ j))) (C σ)
  change dist (charFun ((μ n).map (X n)) t) (C σ) < ε
  linarith

end NHBandPoisson
