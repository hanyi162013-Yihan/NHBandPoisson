module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Complex.Basic

/-! A common absolute mass bound allows a limit of section integrals
to be integrated against the finite measure of their outer parameters. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace NHBandPoisson

theorem eventually_integrable_and_tendsto_crossoverIntegratedSectionLimit
    {U : Type*} [MeasurableSpace U] (η : Measure U) [IsFiniteMeasure η]
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (ν : ∀ n,Measure (Ω n)) [∀ n,SFinite (ν n)]
    (F : ∀ n,U×(Ω n)→ℂ) (hF : ∀ n,Measurable (F n))
    (G : U→ℂ) {C : ℝ}
    (hDom : ∀ᶠ n in atTop,∀ u,Integrable (fun z ↦ F n (u,z)) (ν n) ∧
      (∫ z,‖F n (u,z)‖ ∂ν n)≤C)
    (hLimit : ∀ᵐ u ∂η,Tendsto (fun n ↦ ∫ z,F n (u,z) ∂ν n) atTop (𝓝 (G u))) :
    (∀ᶠ n in atTop,Integrable (F n) (η.prod (ν n))) ∧
      Tendsto (fun n ↦ ∫ p,F n p ∂η.prod (ν n)) atTop (𝓝 (∫ u,G u ∂η)) := by
  let I n (u : U) := ∫ z,F n (u,z) ∂ν n
  let A n (u : U) := ∫ z,‖F n (u,z)‖ ∂ν n
  have hI n : StronglyMeasurable (I n) := (hF n).stronglyMeasurable.integral_prod_right'
  have hA n : StronglyMeasurable (A n) := (hF n).norm.stronglyMeasurable.integral_prod_right'
  have hNI n u : ‖I n u‖≤A n u := norm_integral_le_integral_norm _
  have hNA n u : 0≤A n u := integral_nonneg fun _ ↦ norm_nonneg _
  have hFInt : ∀ᶠ n in atTop,Integrable (F n) (η.prod (ν n)) := by
    filter_upwards [hDom] with n hn
    refine (integrable_prod_iff (hF n).aestronglyMeasurable).mpr ⟨.of_forall fun u ↦ (hn u).1,?_⟩
    exact (integrable_const C).mono' (hA n).aestronglyMeasurable
      (.of_forall fun u ↦ by rw [Real.norm_of_nonneg (hNA n u)]; exact (hn u).2)
  refine ⟨hFInt,?_⟩
  have hDCT := tendsto_integral_filter_of_dominated_convergence (μ:=η) (fun _ ↦ C)
    (.of_forall fun n ↦ (hI n).aestronglyMeasurable)
    (hDom.mono fun n hn ↦ .of_forall fun u ↦ (hNI n u).trans (hn u).2)
    (integrable_const C) hLimit
  refine hDCT.congr' ?_
  filter_upwards [hFInt] with n hn
  exact (integral_prod _ hn).symm

theorem eventually_integrable_and_integral_norm_le_of_tendsto_integral_norm_sub
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (ν : ∀ n,Measure (Ω n)) (F : ∀ n,Ω n→ℂ) (c : ℂ) {C : ℝ≥0∞} (hC : C≠⊤)
    (hMass : ∀ᶠ n in atTop,ν n Set.univ≤C)
    (hI : ∀ᶠ n in atTop,Integrable (fun z ↦ F n z-c) (ν n))
    (hL : Tendsto (fun n ↦ ∫ z,‖F n z-c‖ ∂ν n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,Integrable (F n) (ν n) ∧ (∫ z,‖F n z‖ ∂ν n)≤1+‖c‖*C.toReal := by
  filter_upwards [hMass,hI,hL.eventually_le_const zero_lt_one] with n hn hi hErr
  let : IsFiniteMeasure (ν n) := ⟨hn.trans_lt hC.lt_top⟩
  have heq : (fun z ↦ F n z-c)+(fun _ ↦ c)=F n := funext fun _ ↦ sub_add_cancel _ _
  have hf := hi.add (integrable_const c)
  rw [heq] at hf
  refine ⟨hf,?_⟩
  have hnR : (ν n).real Set.univ≤C.toReal := ENNReal.toReal_mono hC hn
  refine (integral_mono hf.norm (hi.norm.add (integrable_const ‖c‖)) (fun z ↦ ?_)).trans ?_
  · change ‖F n z‖≤‖F n z-c‖+‖c‖
    simpa only [sub_add_cancel] using norm_add_le (F n z-c) c
  · change (∫ z,‖F n z-c‖+‖c‖ ∂ν n)≤_
    rw [integral_add hi.norm (integrable_const _),integral_const,smul_eq_mul,mul_comm ((ν n).real Set.univ)]
    exact add_le_add hErr (mul_le_mul_of_nonneg_left hnR (norm_nonneg _))

end NHBandPoisson
