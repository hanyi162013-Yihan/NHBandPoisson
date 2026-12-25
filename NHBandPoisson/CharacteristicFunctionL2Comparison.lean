module

public import NHBandPoisson.SquareMomentComparison
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A coupling with small mean square error also has nearby
characteristic functions. For centered observables the bound uses
the variance of the difference. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology

namespace NHBandPoisson

def centeredObservation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (p : Ω) : ℝ :=
  X p-(∫ q,X q ∂μ)

theorem measurable_centeredObservation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) : Measurable (centeredObservation μ X) :=
  hX.sub_const _

theorem integral_centeredObservation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) :
    (∫ p, centeredObservation μ X p ∂μ) = 0 := by
  unfold centeredObservation
  rw [integral_sub hX (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]

theorem centeredObservation_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ) (p : Ω) :
    centeredObservation μ X p-centeredObservation μ Y p = centeredObservation μ (X-Y) p := by
  unfold centeredObservation
  rw [integral_sub' hX hY]
  change X p-(∫ q, X q ∂μ)-(Y p-(∫ q, Y q ∂μ)) =
    X p-Y p-((∫ q, X q ∂μ)-(∫ q, Y q ∂μ))
  ring

theorem centeredObservation_comp_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Ω'} (hf : MeasurePreserving f μ ν)
    {X : Ω' → ℝ} (hX : Measurable X) :
    centeredObservation μ (X ∘ f) = centeredObservation ν X ∘ f := by
  funext p
  simp only [centeredObservation,Function.comp_apply]
  rw [← hf.map_eq,integral_map hf.measurable.aemeasurable hX.aestronglyMeasurable]

theorem centeredObservation_finsetSum {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset I) {X : I → Ω → ℝ} (hX : ∀ i ∈ s, Integrable (X i) μ) (p : Ω) :
    centeredObservation μ (fun q ↦ ∑ i ∈ s, X i q) p = ∑ i ∈ s, centeredObservation μ (X i) p := by
  simp only [centeredObservation,integral_finsetSum s hX,Finset.sum_sub_distrib]

theorem norm_exp_mul_I_sub_le (a b : ℝ) :
    ‖exp ((a:ℂ)*I)-exp ((b:ℂ)*I)‖ ≤ 2*|a-b| := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  have hc := Real.lipschitzWith_cos.dist_le_mul a b
  have hs := Real.lipschitzWith_sin.dist_le_mul a b
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hc hs
  linarith

theorem norm_charFun_map_sub_le_sqrt_integral_sq_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (t : ℝ) :
    ‖charFun (μ.map X) t-charFun (μ.map Y) t‖ ≤ 2*|t| * Real.sqrt (∫ p, (X p-Y p)^2 ∂μ) := by
  let e (x : ℝ) := exp ((↑(t*x):ℂ)*I)
  have he : Measurable e := by dsimp [e]; fun_prop
  have hChar (Z : Ω → ℝ) (hZ : MemLp Z 2 μ) :
      charFun (μ.map Z) t = ∫ p, e (Z p) ∂μ := by
    rw [charFun_apply_real]
    have hE (x : ℝ) : exp ((t:ℂ)*(x:ℂ)*I) = e x := by simp only [e,ofReal_mul]
    simp_rw [hE]
    exact integral_map hZ.aemeasurable he.aestronglyMeasurable
  have hI (Z : Ω → ℝ) (hZ : MemLp Z 2 μ) :
      Integrable (fun p ↦ e (Z p)) μ :=
    (integrable_const (1:ℝ)).mono' (he.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by change ‖exp ((↑(t*Z p):ℂ)*I)‖ ≤ 1; rw [Complex.norm_exp_ofReal_mul_I])
  rw [hChar X hX,hChar Y hY,← integral_sub (hI X hX) (hI Y hY)]
  have hD := hX.sub hY
  have hAbs : Integrable (fun p ↦ |X p-Y p|) μ := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hD.integrable (by norm_num)).norm
  calc
    _ ≤ ∫ p, (2*|t|) * |X p-Y p| ∂μ := by
      apply norm_integral_le_of_norm_le (hAbs.const_mul _)
      apply ae_of_all
      intro p
      change ‖e (X p)-e (Y p)‖ ≤ _
      refine (norm_exp_mul_I_sub_le (t*X p) (t*Y p)).trans_eq ?_
      rw [← mul_sub,abs_mul]
      ring
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_integral_sq hD) (by positivity)

theorem norm_charFun_centeredObservation_map_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (t : ℝ) :
    ‖charFun (μ.map (centeredObservation μ X)) t -
      charFun (μ.map (centeredObservation μ Y)) t‖ ≤ 2*|t| * Real.sqrt (Var[X-Y;μ]) := by
  have hXC : MemLp (centeredObservation μ X) 2 μ := hX.sub (memLp_const _)
  have hYC : MemLp (centeredObservation μ Y) 2 μ := hY.sub (memLp_const _)
  have h := norm_charFun_map_sub_le_sqrt_integral_sq_sub hXC hYC t
  simp_rw [centeredObservation_sub (hX.integrable (by norm_num)) (hY.integrable (by norm_num))] at h
  rwa [variance_eq_integral (hX.sub hY).aemeasurable]

end NHBandPoisson
