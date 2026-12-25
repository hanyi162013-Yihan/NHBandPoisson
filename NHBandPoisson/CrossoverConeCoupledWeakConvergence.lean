module

public import NHBandPoisson.SquareMomentComparison
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A coupling whose mean-square distance vanishes transfers weak
convergence from either marginal to the other. -/

public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace NHBandPoisson

set_option maxHeartbeats 1500000 in
theorem tendsto_probabilityMeasure_map_snd_of_mean_sq_coupling
    {J E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {l : Filter J} [l.IsCountablyGenerated] (π : J → ProbabilityMeasure (E × E))
    {μ : ProbabilityMeasure E}
    (hF : Tendsto (fun j ↦ (π j).map Prod.fst) l (𝓝 μ))
    (hCost : Tendsto (fun j ↦ ∫⁻ p : E × E, ENNReal.ofReal ((dist p.1 p.2)^2) ∂(π j : Measure (E × E)))
      l (𝓝 0)) :
    Tendsto (fun j ↦ (π j).map Prod.snd) l (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hf0 ⟨K,hK⟩
  have hFf := tendsto_iff_forall_lipschitz_integral_tendsto.mp hF f hf0 ⟨K,hK⟩
  let g (p : E × E) := dist p.1 p.2
  let C (j : J) := ∫⁻ p, ENNReal.ofReal ((g p)^2) ∂(π j : Measure (E × E))
  have hC : Tendsto C l (𝓝 0) := hCost
  have hg : Continuous g := continuous_fst.dist continuous_snd
  have hf : Continuous f := hK.continuous
  have hfB : ∃ B : ℝ, ∀ x, |f x| ≤ B := by
    obtain ⟨C,hC⟩ := hf0
    by_cases hE : Nonempty E
    · obtain ⟨x₀⟩ := hE
      refine ⟨C+|f x₀|,fun x ↦ ?_⟩
      have h := hC x x₀
      rw [Real.dist_eq] at h
      calc
        _ = |(f x-f x₀)+f x₀| := by congr 1; ring
        _ ≤ _ := (abs_add_le ..).trans (add_le_add_left h _)
    · exact ⟨0,fun x ↦ (hE ⟨x⟩).elim⟩
  obtain ⟨B,hB⟩ := hfB
  let Δ (j : J) := (∫ x, f x ∂((π j).map Prod.snd : Measure E)) -
    ∫ x, f x ∂((π j).map Prod.fst : Measure E)
  have hBound : ∀ᶠ j in l, ‖Δ j‖ ≤ (K:ℝ)*Real.sqrt (C j).toReal := by
    filter_upwards [hC.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 from zero_lt_one))] with j hj
    let Q := (π j : Measure (E × E))
    have hFin : C j < ∞ := hj.trans ENNReal.one_lt_top
    have hg₂ : Integrable (fun p : E × E ↦ (g p)^2) Q :=
      ⟨(hg.pow 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all Q fun _ ↦ sq_nonneg _)).mpr hFin⟩
    have hLp : MemLp g 2 Q := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hg₂
    have hInt₁ : Integrable (fun p : E × E ↦ f p.1) Q :=
      (integrable_const B).mono' ((hf.measurable.comp measurable_fst).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hB p.1)
    have hInt₂ : Integrable (fun p : E × E ↦ f p.2) Q :=
      (integrable_const B).mono' ((hf.measurable.comp measurable_snd).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hB p.2)
    have hSq : (C j).toReal = ∫ p, (g p)^2 ∂Q := by
      rw [show C j = ∫⁻ p, ENNReal.ofReal ((g p)^2) ∂Q from rfl,
        ← ofReal_integral_eq_lintegral_ofReal hg₂ (ae_of_all Q fun _ ↦ sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hI₁ := integral_map (μ := Q) measurable_fst.aemeasurable
      (hf.aestronglyMeasurable (μ := Q.map Prod.fst))
    have hI₂ := integral_map (μ := Q) measurable_snd.aemeasurable
      (hf.aestronglyMeasurable (μ := Q.map Prod.snd))
    change ‖(∫ x, f x ∂Q.map Prod.snd)-(∫ x, f x ∂Q.map Prod.fst)‖ ≤ _
    rw [hI₁,hI₂,← integral_sub hInt₂ hInt₁,hSq]
    calc
      _ ≤ ∫ p, ‖f p.2-f p.1‖ ∂Q := norm_integral_le_integral_norm _
      _ ≤ ∫ p, (K:ℝ)*g p ∂Q := by
        apply integral_mono (hInt₂.sub hInt₁).norm ((hLp.integrable (by norm_num)).const_mul _)
        intro p
        change ‖f p.2-f p.1‖ ≤ (K:ℝ)*dist p.1 p.2
        rw [Real.norm_eq_abs,← Real.dist_eq,dist_comm p.1 p.2]
        exact hK.dist_le_mul _ _
      _ ≤ _ := by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
        have h : (fun p ↦ |g p|) = g := funext fun p ↦ abs_of_nonneg dist_nonneg
        simpa only [h] using integral_abs_le_sqrt_integral_sq hLp
  have hT := ((Real.continuous_sqrt.tendsto (0:ℝ)).comp
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hC)).const_mul (K:ℝ)
  simp only [Real.sqrt_zero,mul_zero,Function.comp_def] at hT
  have hΔ : Tendsto Δ l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hBound hT)
  simpa only [Δ,zero_add,sub_add_cancel] using hΔ.add hFf

end NHBandPoisson
