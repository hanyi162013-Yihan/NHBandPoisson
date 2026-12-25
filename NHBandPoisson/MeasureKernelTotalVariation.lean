module

public import NHBandPoisson.RingWindowMarkTotalVariation
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! A uniform total variation comparison of kernels preserves the
spectral marginal in their joint laws. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson

theorem measureReal_compProd_eq_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (K : Kernel X Y) [IsMarkovKernel K]
    {S : Set (X × Y)} (hS : MeasurableSet S) :
    (μ ⊗ₘ K).real S = ∫ x, (K x).real (Prod.mk x ⁻¹' S) ∂μ := by
  let g (x : X) := K x (Prod.mk x ⁻¹' S)
  have hg : Measurable g := Kernel.measurable_kernel_prodMk_left hS
  rw [measureReal_def,Measure.compProd_apply hS]
  exact (integral_toReal hg.aemeasurable (ae_of_all _ fun x ↦ measure_lt_top (K x) _)).symm

theorem tvDist_compProd_le_of_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    {ε : ℝ} (_hε : 0 ≤ ε) (h : ∀ᵐ x ∂μ, tvDist (K x) (L x) ≤ ε) :
    tvDist (μ ⊗ₘ K) (μ ⊗ₘ L) ≤ ε := by
  refine (tvDist_le_two_mul_of_forall_probReal_sub_le (μ ⊗ₘ K) (μ ⊗ₘ L) (ε := ε/2) ?_).trans_eq (by ring)
  intro S hS
  let A (x : X) := Prod.mk x ⁻¹' S
  let f (x : X) := (K x).real (A x)
  let g (x : X) := (L x).real (A x)
  have hInt (J : Kernel X Y) [IsMarkovKernel J] : Integrable (fun x ↦ (J x).real (A x)) μ := by
    have hJ : Measurable (fun x ↦ (J x).real (A x)) := ENNReal.measurable_toReal.comp
      (Kernel.measurable_kernel_prodMk_left hS)
    refine integrable_of_measurable_abs_le (M := (1:ℝ)) hJ (fun x ↦ ?_)
    rw [abs_of_nonneg measureReal_nonneg,← probReal_univ (μ := J x)]
    exact measureReal_mono (subset_univ _)
  rw [measureReal_compProd_eq_integral μ K hS,measureReal_compProd_eq_integral μ L hS]
  change |(∫ x, f x ∂μ)-(∫ x, g x ∂μ)| ≤ ε/2
  rw [← integral_sub (hInt K) (hInt L),← Real.norm_eq_abs]
  have hPoint : ∀ᵐ x ∂μ, ‖f x-g x‖ ≤ ε/2 := by
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs]
    have hA : MeasurableSet (A x) := hS.preimage (measurable_const.prodMk measurable_id)
    exact (abs_probReal_sub_le_half_tvDist (K x) (L x) hA).trans
      (div_le_div_of_nonneg_right hx (by norm_num))
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hPoint

theorem restrict_prod_univ_compProd_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsSFiniteKernel K]
    {U : Set X} (hU : MeasurableSet U) :
    (μ ⊗ₘ K).restrict (U ×ˢ univ) = (μ.restrict U) ⊗ₘ K := by
  ext S hS
  rw [Measure.restrict_apply hS,Measure.compProd_apply (hS.inter (hU.prod MeasurableSet.univ)),
    Measure.compProd_apply hS,← lintegral_indicator hU]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ U
  · simp [h,preimage_inter]
  · have hE : Prod.mk x ⁻¹' (S ∩ U ×ˢ (univ : Set Y)) = ∅ := by
      ext y
      simp [h]
    rw [hE,measure_empty,indicator_of_notMem h]

theorem measure_eq_fst_compProd_of_lintegral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsFiniteMeasure P] (μ : Measure X)
    (K : Kernel X Y) [IsMarkovKernel K]
    (g : X → X) (hg : Measurable g) (D : X → ℝ≥0∞) (hD : Measurable D)
    (h : ∀ (F : X × Y → ℝ≥0∞), Measurable F →
      (∫⁻ p, F p ∂P) = ∫⁻ x, D x*(∫⁻ y, F (g x,y) ∂K (g x)) ∂μ) :
    P = P.fst ⊗ₘ K := by
  have hMarg : P.fst = (μ.withDensity D).map g := by
    apply Measure.ext_of_lintegral
    intro F hF
    rw [Measure.fst,lintegral_map hF measurable_fst,lintegral_map hF hg]
    change _ = ∫⁻ x, (F ∘ g) x ∂μ.withDensity D
    rw [lintegral_withDensity_eq_lintegral_mul _ hD (hF.comp hg)]
    change (∫⁻ p, (F ∘ Prod.fst) p ∂P) = _
    rw [h (F ∘ Prod.fst) (hF.comp measurable_fst)]
    simp only [Function.comp_apply,lintegral_const,measure_univ,mul_one]
    rfl
  apply Measure.ext_of_lintegral
  intro F hF
  let H (x : X) := ∫⁻ y, F (x,y) ∂K x
  have hInt : Measurable H := hF.lintegral_kernel_prod_right'
  rw [Measure.lintegral_compProd hF,hMarg]
  change _ = ∫⁻ x, H x ∂(μ.withDensity D).map g
  rw [lintegral_map hInt hg]
  change _ = ∫⁻ x, (H ∘ g) x ∂μ.withDensity D
  rw [lintegral_withDensity_eq_lintegral_mul _ hD (hInt.comp hg)]
  exact h F hF

theorem cond_compProd_prod_univ_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsMarkovKernel K]
    {U : Set X} (hU : MeasurableSet U) :
    ProbabilityTheory.cond (μ ⊗ₘ K) (U ×ˢ univ) = (ProbabilityTheory.cond μ U) ⊗ₘ K := by
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,restrict_prod_univ_compProd_eq μ K hU,
    Measure.compProd_apply_prod hU MeasurableSet.univ,Measure.compProd_smul_left]
  simp only [measure_univ,lintegral_const]
  rw [Measure.restrict_apply_univ]
  exact congrArg (fun a : ℝ≥0∞ ↦ a⁻¹ • ((μ.restrict U) ⊗ₘ K)) (one_mul _)

end NHBandPoisson
