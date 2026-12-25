module

public import NHBandPoisson.CrossoverRankOnePalmProfile

/-! The exponential tilt of the positive bridge and the oscillatory
expectation of the independent angular bridge have reciprocal
normalizers in the continuum Palm mark. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NHBandPoisson

theorem crossover_gaussian_exponential_phase_cancellation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {v : ℝ≥0}
    (h : HasLaw f (gaussianReal 0 v) μ) (g : Ω → ℂ) :
    (∫ x, Complex.exp (-(f x:ℂ)*Complex.I) ∂μ)*
      (∫ x, (Real.exp (f x):ℂ)*g x ∂μ)=∫ x, g x ∂μ.tilted f := by
  have hExp : (∫ x, Real.exp (f x) ∂μ)=Real.exp ((v:ℝ)/2) := by
    simpa only [mgf,one_mul,mul_one,zero_mul,zero_add,one_pow] using mgf_gaussianReal h (1:ℝ)
  have hPhase : (∫ x, Complex.exp (-(f x:ℂ)*Complex.I) ∂μ)=Complex.exp (-((v:ℝ):ℂ)/2) := by
    have hChar := charFun_gaussianReal (μ:=0) (v:=v) (-1)
    rw [← h.map_eq,charFun_apply_real] at hChar
    have hC : Measurable (fun y : ℝ ↦ Complex.exp (-(y:ℂ)*Complex.I)) := by fun_prop
    have hMap := integral_map (f:=fun y : ℝ ↦ Complex.exp (-(y:ℂ)*Complex.I))
      h.aemeasurable hC.aestronglyMeasurable
    rw [show (fun y : ℝ ↦ Complex.exp (((-1:ℝ):ℂ)*(y:ℂ)*Complex.I))=
      fun y : ℝ ↦ Complex.exp (-(y:ℂ)*Complex.I) by funext y; norm_num] at hChar
    rw [← hMap]
    exact hChar.trans (by congr 1; norm_num; ring)
  rw [hPhase,integral_tilted,hExp,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ ?_
  dsimp only
  have hNorm : ((Real.exp ((v:ℝ)/2)):ℂ)⁻¹=Complex.exp (-((v:ℝ):ℂ)/2) := by
    rw [Complex.ofReal_exp,← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [Complex.real_smul,Complex.ofReal_div]
  rw [div_eq_mul_inv (Real.exp (f x):ℂ) (Real.exp ((v:ℝ)/2):ℂ),hNorm]
  ring

theorem exists_crossoverBrownianBridge_increment_hasLaw (T : ℝ) (hT : 0≤T)
    (s t : unitInterval) :
    ∃ v : ℝ≥0, HasLaw (fun f : C(unitInterval, ℝ) ↦ f s-f t)
      (gaussianReal 0 v) (crossoverBrownianBridgePathLaw T) := by
  let u : Fin 2 → unitInterval := ![s,t]
  let E := EuclideanSpace ℝ (Fin 2)
  let A := crossoverBridgeCovariance T u
  let G (f : C(unitInterval, ℝ)) : E := WithLp.toLp 2 (fun i ↦ f (u i))
  let L : E →L[ℝ] ℝ := PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0-PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  let μ := (crossoverBrownianBridgePathLaw T : Measure C(unitInterval, ℝ))
  have hG : Measurable G :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp
      ((continuous_pi fun i ↦ continuous_eval_const (u i)).measurable)
  have hMarg : μ.map G=multivariateGaussian 0 A :=
    (hasCrossoverBrownianBridgeMarginals_pathLaw hT 1 u).2
  have hF : (fun f : C(unitInterval, ℝ) ↦ f s-f t)=L ∘ G := rfl
  rw [hF]
  have hLaw : HasGaussianLaw (L ∘ G) μ := by
    refine ⟨(L.continuous.measurable.comp hG).aemeasurable,?_⟩
    rw [← Measure.map_map L.continuous.measurable hG,hMarg]
    infer_instance
  refine ⟨(variance L (multivariateGaussian (0:E) A)).toNNReal,hLaw.aemeasurable,?_⟩
  rw [← Measure.map_map L.continuous.measurable hG,hMarg,IsGaussian.map_eq_gaussianReal]
  rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id L,
    integral_id_multivariateGaussian,map_zero]

theorem crossoverBrownianBridge_increment_phase_cancellation (T : ℝ) (hT : 0≤T) (s t : unitInterval)
    (g : C(unitInterval, ℝ) → ℂ) (hg : Measurable g) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure C(unitInterval, ℝ))
    (∫ y, Complex.exp (-((y s-y t:ℝ):ℂ)*Complex.I) ∂μ)*
      (∫ x, (Real.exp (x s-x t):ℂ)*g x ∂μ)=
      ∫ x, g (x+crossoverBridgeDrift T s t) ∂μ := by
  intro μ
  obtain ⟨v,hLaw⟩ := exists_crossoverBrownianBridge_increment_hasLaw T hT s t
  have h := crossover_gaussian_exponential_phase_cancellation hLaw g
  rw [crossoverBrownianBridgePathLaw_tilted_increment hT s t] at h
  have hAdd : Measurable (fun f : C(unitInterval, ℝ) ↦ f+crossoverBridgeDrift T s t) :=
    (continuous_id.add continuous_const).measurable
  exact h.trans (integral_map hAdd.aemeasurable hg.aestronglyMeasurable)

end NHBandPoisson
