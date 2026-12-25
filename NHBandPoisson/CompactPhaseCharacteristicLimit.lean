module

public import NHBandPoisson.CompactPhaseCharacteristicComparison
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Comparison of scalar phase laws by the characteristic tests used
for the compact heat and compact heat bridge measures. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem norm_integral_compactPhaseCharacter_sub_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ξ : ℝ) {F H : X→ℝ} (hF : Measurable F) (hH : Measurable H) :
    ‖(∫ x,compactPhaseCharacter ξ (F x) ∂μ)-(∫ x,compactPhaseCharacter ξ (H x) ∂μ)‖≤
      ∫ x,‖compactPhaseCharacter ξ (F x)-compactPhaseCharacter ξ (H x)‖ ∂μ := by
  have hI {J : X→ℝ} (hJ : Measurable J) : Integrable (compactPhaseCharacter ξ ∘ J) μ := by
    refine (integrable_const (1:ℝ)).mono' ((measurable_compactPhaseCharacter ξ).comp hJ).aestronglyMeasurable ?_
    exact ae_of_all _ fun _ ↦ (norm_compactPhaseCharacter _ _).le
  have hSub := integral_sub (hI hF) (hI hH)
  simp only [Function.comp_apply] at hSub
  rw [← hSub]
  exact norm_integral_le_integral_norm _

theorem charFun_probabilityMeasure_map_compactPhaseCharacter
    {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)
    {F : X→ℝ} (hF : Measurable F) (ξ : ℝ) :
    charFun (μ.map F : Measure ℝ) ξ =
      ∫ x,compactPhaseCharacter ξ (F x) ∂(μ:Measure X) := by
  simp only [charFun_apply_real,ProbabilityMeasure.toMeasure_map]
  simp_rw [mul_comm _ Complex.I,← Complex.ofReal_mul]
  change (∫ x,compactPhaseCharacter ξ x ∂(μ:Measure X).map F) = _
  exact integral_map hF.aemeasurable (measurable_compactPhaseCharacter ξ).aestronglyMeasurable

theorem tendsto_integral_norm_compactPhaseCharacter_zero_of_readout_diff
    {X Y : ℕ→Type*} [∀ n,MeasurableSpace (X n)] (μ : ∀ n,Measure (X n))
    [∀ n,IsProbabilityMeasure (μ n)] (ξ : ℝ)
    (z z' : ∀ n,X n→Y n) (g : ∀ n,Y n→ℝ)
    (hg : ∀ n,Measurable (g n ∘ z n)) (hg' : ∀ n,Measurable (g n ∘ z' n))
    (h : Tendsto (fun n ↦ μ n {x | z n x≠z' n x}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x,‖compactPhaseCharacter ξ (g n (z n x))-
      compactPhaseCharacter ξ (g n (z' n x))‖ ∂μ n) atTop (𝓝 0) := by
  have hSub (n : ℕ) : {x : X n | g n (z n x)≠g n (z' n x)} ⊆ {x | z n x≠z' n x} :=
    fun _ hx he ↦ hx (congrArg (g n) he)
  have hBad : Tendsto (fun n ↦ μ n {x | g n (z n x)≠g n (z' n x)}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ measure_mono (hSub n))
  exact tendsto_integral_norm_compactPhaseCharacter_sub_zero_of_diff_measure μ ξ
    (fun n ↦ g n ∘ z n) (fun n ↦ g n ∘ z' n) hg hg' hBad

theorem tendsto_probabilityMeasure_map_of_compactPhaseCharacter_sub_zero
    {X : ℕ→Type*} [∀ n,MeasurableSpace (X n)]
    (μ ν : ∀ n,ProbabilityMeasure (X n)) (F H : ∀ n,X n→ℝ)
    (hF : ∀ n,Measurable (F n)) (hH : ∀ n,Measurable (H n))
    (A : ProbabilityMeasure ℝ)
    (hA : Tendsto (fun n ↦ (ν n).map (H n)) atTop (𝓝 A))
    (hC : ∀ ξ : ℝ,Tendsto (fun n ↦
      (∫ x,compactPhaseCharacter ξ (F n x) ∂(μ n:Measure _))-
      (∫ x,compactPhaseCharacter ξ (H n x) ∂(ν n:Measure _))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).map (F n)) atTop (𝓝 A) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro ξ
  have h := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hA ξ)
  rw [show (fun n ↦ charFun (ν n |>.map (H n) : Measure ℝ) ξ) =
      (fun n ↦ ∫ x,compactPhaseCharacter ξ (H n x) ∂(ν n:Measure _)) from
        funext fun n ↦ charFun_probabilityMeasure_map_compactPhaseCharacter (ν n) (hH n) ξ] at h
  rw [show (fun n ↦ charFun (μ n |>.map (F n) : Measure ℝ) ξ) =
      (fun n ↦ ∫ x,compactPhaseCharacter ξ (F n x) ∂(μ n:Measure _)) from
        funext fun n ↦ charFun_probabilityMeasure_map_compactPhaseCharacter (μ n) (hF n) ξ]
  simpa only [zero_add,sub_add_cancel] using (hC ξ).add h

end NHBandPoisson
