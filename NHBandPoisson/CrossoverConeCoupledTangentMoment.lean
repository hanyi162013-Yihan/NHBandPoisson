module

public import NHBandPoisson.CrossoverConeMaximalMeasureCoupling
public import NHBandPoisson.SquareMomentComparison
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! A maximal coupling turns total variation convergence and
bounded fourth moments into mean-square convergence of the difference. -/

public noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson

set_option maxHeartbeats 2000000 in
theorem exists_probabilityMeasure_coupling_integral_sub_sq_le_tvDist {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ ν : ProbabilityMeasure E) (hμ : MemLp (id : E → E) 4 (μ : Measure E))
    (hν : MemLp (id : E → E) 4 (ν : Measure E)) :
    ∃ π : ProbabilityMeasure (E × E), π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
      MemLp (fun p : E × E ↦ p.1-p.2) 4 (π : Measure (E × E)) ∧
      (∫ p : E × E, ‖p.1-p.2‖^2 ∂(π : Measure (E × E))) ≤
        Real.sqrt (8*((∫ x : E, ‖x‖^4 ∂(μ : Measure E))+(∫ y : E, ‖y‖^4 ∂(ν : Measure E)))) *
          Real.sqrt (tvDist (μ : Measure E) ν/2) := by
  obtain ⟨π,hπ₁,hπ₂,hπ⟩ := exists_probabilityMeasure_coupling_offDiagonal_le_tvDist μ ν
  let Q := (π : Measure (E × E))
  have hπ₁' : Q.map Prod.fst = (μ : Measure E) := congrArg Subtype.val hπ₁
  have hπ₂' : Q.map Prod.snd = (ν : Measure E) := congrArg Subtype.val hπ₂
  have hF : MemLp (Prod.fst : E × E → E) 4 Q := by
    have h : MemLp (id : E → E) 4 (Q.map Prod.fst) := hπ₁' ▸ hμ
    exact h.comp_of_map measurable_fst.aemeasurable
  have hG : MemLp (Prod.snd : E × E → E) 4 Q := by
    have h : MemLp (id : E → E) 4 (Q.map Prod.snd) := hπ₂' ▸ hν
    exact h.comp_of_map measurable_snd.aemeasurable
  have hDiff : MemLp (fun p : E × E ↦ p.1-p.2) 4 Q := hF.sub hG
  refine ⟨π,hπ₁,hπ₂,hDiff,?_⟩
  let f (p : E × E) := ‖p.1-p.2‖^2
  let U := {p : E × E | p.1 ≠ p.2}
  have hU : MeasurableSet U := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  let g := U.indicator (fun _ : E × E ↦ (1:ℝ))
  have hf : Measurable f := by unfold f; fun_prop
  have hDiff₄ : Integrable (fun p : E × E ↦ ‖p.1-p.2‖^4) Q :=
    hDiff.integrable_norm_pow (by decide)
  have hf2 (p : E × E) : (f p)^2 = ‖p.1-p.2‖^4 := by unfold f; ring
  have hfLp : MemLp f 2 Q := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    (by simpa only [hf2] using hDiff₄)
  have hgLp : MemLp g 2 Q := MemLp.indicator hU.nullMeasurableSet (memLp_const (1:ℝ))
  have hfg (p : E × E) : ‖f p‖*‖g p‖ = f p := by
    by_cases h : p.1 = p.2
    · simp [f,h]
    · have hp : p ∈ U := h
      simp only [g,indicator_of_mem hp,norm_one,mul_one]
      exact Real.norm_of_nonneg (by unfold f; positivity)
  have hg2 : (∫ p, (g p)^2 ∂Q) = Q.real U := by
    have h (p : E × E) : (g p)^2 = g p := by
      by_cases hp : p ∈ U <;> simp [g,hp]
    simp_rw [h]
    rw [show g = U.indicator (fun _ : E × E ↦ (1:ℝ)) from rfl,integral_indicator hU,integral_const,
      smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ,← measureReal_def]
  have hFourth : (∫ p : E × E, ‖p.1-p.2‖^4 ∂Q) ≤
      8*((∫ x : E, ‖x‖^4 ∂(μ : Measure E))+(∫ y : E, ‖y‖^4 ∂(ν : Measure E))) := by
    have hI₁ : Integrable (fun p : E × E ↦ ‖p.1‖^4) Q := hF.integrable_norm_pow (by decide)
    have hI₂ : Integrable (fun p : E × E ↦ ‖p.2‖^4) Q := hG.integrable_norm_pow (by decide)
    have h₁ := integral_map (μ := Q) measurable_fst.aemeasurable ((continuous_norm.pow 4).aestronglyMeasurable (μ := Q.map Prod.fst))
    have h₂ := integral_map (μ := Q) measurable_snd.aemeasurable ((continuous_norm.pow 4).aestronglyMeasurable (μ := Q.map Prod.snd))
    rw [hπ₁'] at h₁
    rw [hπ₂'] at h₂
    change (∫ x : E, ‖x‖^4 ∂(μ : Measure E)) = (∫ p : E × E, ‖p.1‖^4 ∂Q) at h₁
    change (∫ x : E, ‖x‖^4 ∂(ν : Measure E)) = (∫ p : E × E, ‖p.2‖^4 ∂Q) at h₂
    calc
      _ ≤ ∫ p : E × E, 8*(‖p.1‖^4+‖p.2‖^4) ∂Q := by
        refine integral_mono hDiff₄ ((hI₁.add hI₂).const_mul _) ?_
        intro p
        have hN := norm_sub_le p.1 p.2
        have hSq : (‖p.1‖+‖p.2‖)^2 ≤ 2*(‖p.1‖^2+‖p.2‖^2) := by
          nlinarith only [sq_nonneg (‖p.1‖-‖p.2‖)]
        have hFourth := pow_le_pow_left₀ (sq_nonneg _) hSq 2
        have hSq2 : (‖p.1‖^2+‖p.2‖^2)^2 ≤ 2*(‖p.1‖^4+‖p.2‖^4) := by
          nlinarith only [sq_nonneg (‖p.1‖^2-‖p.2‖^2)]
        exact (pow_le_pow_left₀ (norm_nonneg _) hN 4).trans (by nlinarith only [hFourth,hSq2])
      _ = _ := by rw [integral_const_mul,integral_add hI₁ hI₂,← h₁,← h₂]
  calc
    _ ≤ Real.sqrt (∫ p : E × E, ‖p.1-p.2‖^4 ∂Q) * Real.sqrt (Q.real U) := by
      simpa only [hfg,hf2,hg2,f] using integral_mul_norm_le_sqrt_integral_sq hfLp hgLp
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hFourth) (Real.sqrt_le_sqrt hπ)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end NHBandPoisson
