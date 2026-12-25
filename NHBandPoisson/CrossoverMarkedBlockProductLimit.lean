module

public import NHBandPoisson.CrossoverIndependentMarkedProducts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The error from taking the characteristic mark outside an
ordered product of independent blocks vanishes at the critical scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

variable {X A : Type*} [MeasurableSpace X] [NormedRing A] [NormedAlgebra ℂ A]
  [NormedSpace ℝ A] [CompleteSpace A]

set_option maxHeartbeats 6500000 in
theorem tendsto_norm_integral_orderedAlgebraProduct_characteristic_sub_zero
    (N : ℕ→ℕ) (μ : (n : ℕ)→Fin (N n)→Measure X) [∀ n i,IsProbabilityMeasure (μ n i)]
    (f : (n : ℕ)→Fin (N n)→X→A) (c : (n : ℕ)→Fin (N n)→X→ℂ)
    (hf : ∀ n i,Integrable (f n i) (μ n i)) (hc : ∀ n i,Integrable (c n i) (μ n i))
    (hF : ∀ n i x,‖f n i x‖≤1) (hC : ∀ n i x,‖c n i x‖≤1) (hOne : ‖(1:A)‖≤1)
    (t α : ℕ→ℝ) (ht₀ : Tendsto t atTop (𝓝 0)) (hα₀ : Tendsto α atTop (𝓝 0))
    (T P D : ℝ) (hD : 0≤D)
    (hT : ∀ᶠ n in atTop,(N n:ℝ)*t n≤T) (hP : ∀ᶠ n in atTop,(N n:ℝ)*(α n)^2≤P)
    (hCov : ∀ᶠ n in atTop,∀ i,
      ‖(∫ x,c n i x • f n i x ∂μ n i)-(∫ x,c n i x ∂μ n i) • (∫ x,f n i x ∂μ n i)‖≤
        D*(|α n| * t n+(α n)^2*Real.sqrt (t n))) :
    Tendsto (fun n ↦
      ‖(∫ x : Fin (N n)→X,(∏ i,c n i (x i)) •
          orderedAlgebraProduct (fun i ↦ f n i (x i)) ∂Measure.pi (μ n))-
        (∏ i,∫ x,c n i x ∂μ n i) •
          (∫ x : Fin (N n)→X,orderedAlgebraProduct (fun i ↦ f n i (x i)) ∂Measure.pi (μ n))‖)
        atTop (𝓝 0) := by
  have hLim : Tendsto (fun n ↦ D*(T*|α n|+P*Real.sqrt (t n))) atTop (𝓝 0) := by
    have h₁ := (continuous_abs.tendsto 0).comp hα₀
    have h₂ := ht₀.sqrt
    simpa only [Function.comp_def,abs_zero,Real.sqrt_zero,mul_zero,add_zero] using
      (((h₁.const_mul T).add (h₂.const_mul P)).const_mul D)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hT,hP,hCov] with n htn hpn hCn
  refine (norm_integral_orderedAlgebraProduct_characteristic_sub_le (μ n) _ _ (hf n)
    (hc n) (hF n) (hC n) hOne).trans ?_
  have hSum := Finset.sum_le_sum fun (i : Fin (N n)) (_ : i∈Finset.univ) ↦ hCn i
  refine hSum.trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ = D*(((N n:ℝ)*t n)*|α n|+((N n:ℝ)*(α n)^2)*Real.sqrt (t n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right htn (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hpn (Real.sqrt_nonneg _))) hD

end NHBandPoisson
