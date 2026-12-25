module

public import NHBandPoisson.UnitExponentialMaximumConcentration
public import Mathlib.Probability.CentralLimitTheorem

/-! A scalar central limit theorem for continuous square-integrable
scores of independent unit exponentials. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

def unitExpScoreLinearFluctuation (f : ℝ → ℝ) (W : ℕ) (x : Fin W → ℝ) : ℝ :=
  (Real.sqrt W)⁻¹ * ∑ j, f (x j)

theorem continuous_unitExpScoreLinearFluctuation {f : ℝ → ℝ} (hf : Continuous f) (W : ℕ) :
    Continuous (unitExpScoreLinearFluctuation f W) :=
  (continuous_finsetSum _ fun j _ ↦ hf.comp (continuous_apply j)).const_mul _

def unitExpScoreLinearFluctuationLaw {f : ℝ → ℝ} (hf : Continuous f) (W : ℕ) : ProbabilityMeasure ℝ :=
  observationLaw (unitExpSample W) (continuous_unitExpScoreLinearFluctuation hf W).measurable

def unitExpScoreGaussianLaw (f : ℝ → ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (variance f (expMeasure 1)).toNNReal, inferInstance⟩

set_option maxHeartbeats 850000 in
theorem tendsto_unitExpScoreLinearFluctuationLaw (f : ℝ → ℝ) (hf : Continuous f)
    (hLpf : MemLp f 2 (expMeasure 1)) (hMf : (∫ x, f x ∂expMeasure 1) = 0) :
    Tendsto (unitExpScoreLinearFluctuationLaw hf) atTop (𝓝 (unitExpScoreGaussianLaw f)) := by
  let μ := unitExpInfiniteLaw
  let X (i : ℕ) (x : ℕ → ℝ) := f (x i)
  have hX (i : ℕ) : Measurable (X i) :=
    hf.measurable.comp (measurable_pi_apply i)
  have hI : iIndepFun X μ :=
    iIndepFun_infinitePi (X := fun _ ↦ f)
      (fun _ ↦ hf.measurable)
  have hMP (i : ℕ) : MeasurePreserving (fun x : ℕ → ℝ ↦ x i) μ (expMeasure 1) :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval (fun _ ↦ expMeasure 1) i⟩
  have hMap (i : ℕ) : μ.map (X i) = (expMeasure 1).map f := by
    change μ.map (f ∘ fun x : ℕ → ℝ ↦ x i) = _
    rw [← Measure.map_map hf.measurable (hMP i).measurable, (hMP i).map_eq]
  have hIdent (i : ℕ) : IdentDistrib (X i) (X 0) μ μ :=
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, (hMap i).trans (hMap 0).symm⟩
  have hLp : MemLp (X 0) 2 μ :=
    hLpf.comp_measurePreserving (hMP 0)
  have hMean : (∫ x, X 0 x ∂μ) = 0 := by
    have h := integral_map (μ := μ) (hMP 0).measurable.aemeasurable
      hf.aestronglyMeasurable
    rw [(hMP 0).map_eq, hMf] at h
    exact h.symm
  have hVar : variance (X 0) μ = variance f (expMeasure 1) := by
    change variance (f ∘ fun x : ℕ → ℝ ↦ x 0) μ = _
    rw [← variance_map hf.measurable.aemeasurable (hMP 0).measurable.aemeasurable,
      (hMP 0).map_eq]
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (variance (X 0) μ).toNNReal) (unitExpScoreGaussianLaw f : Measure ℝ) := by
    refine ⟨measurable_id.aemeasurable, ?_⟩
    rw [Measure.map_id, hVar]
    rfl
  have hCLT := (tendstoInDistribution_inv_sqrt_mul_sum_sub hY hLp hI hIdent).tendsto
  rw [hMean] at hCLT
  let G n (x : ℕ → ℝ) := unitExpScoreLinearFluctuation f n (unitExpPrefix n x)
  have hG n : Measurable (G n) :=
    (continuous_unitExpScoreLinearFluctuation hf n).measurable.comp (measurable_unitExpPrefix n)
  have hEq (n : ℕ) : (fun x : ℕ → ℝ ↦ (Real.sqrt n)⁻¹ *
      ((∑ k ∈ Finset.range n, X k x) - (n : ℝ) * 0)) = G n := by
    funext x
    simp only [mul_zero, sub_zero, G, unitExpScoreLinearFluctuation, unitExpPrefix, X]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ f (x k)) n).symm
  simp_rw [hEq, Measure.map_id] at hCLT
  have hLaw n : observationLaw μ (hG n) = unitExpScoreLinearFluctuationLaw hf n := by
    apply ProbabilityMeasure.toMeasure_injective
    change μ.map (unitExpScoreLinearFluctuation f n ∘ unitExpPrefix n) =
      (unitExpSample n).map (unitExpScoreLinearFluctuation f n)
    rw [← Measure.map_map (continuous_unitExpScoreLinearFluctuation hf n).measurable
      (measurable_unitExpPrefix n), map_unitExpInfiniteLaw_prefix]
  change Tendsto (fun n ↦ observationLaw μ (hG n)) atTop (𝓝 (unitExpScoreGaussianLaw f)) at hCLT
  simpa only [hLaw] using hCLT

end NHBandPoisson
