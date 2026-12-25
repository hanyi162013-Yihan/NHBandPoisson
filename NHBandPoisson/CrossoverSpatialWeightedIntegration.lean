module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Basic

/-! A common-chart bound for the integrated spatial comparison with a
bounded observable and explicit contributions from the chart exterior. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace NHBandPoisson

theorem norm_integral_mul_sub_le_of_common_chart {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) (hS : MeasurableSet S) (w f g : X → ℂ) (p : X → ℝ) {B e : ℝ}
    (hw : AEStronglyMeasurable w μ) (hB : 0 ≤ B) (hwB : ∀ x, ‖w x‖ ≤ B)
    (hf : Integrable f μ) (hg : Integrable g μ) (hp : IntegrableOn p S μ)
    (h : ∀ x ∈ S, ‖f x - g x‖ ≤ e * p x) :
    ‖(∫ x, w x * f x ∂μ) - ∫ x, w x * g x ∂μ‖ ≤
      B * (e * (∫ x in S, p x ∂μ) + (∫ x in Sᶜ, ‖f x‖ + ‖g x‖ ∂μ)) := by
  let d (x : X) := w x * (f x - g x)
  have hBound : ∀ᵐ x ∂μ, ‖w x‖ ≤ B := .of_forall hwB
  have hd : Integrable d μ := (hf.sub hg).bdd_mul hw hBound
  have hChart : (∫ x in S, ‖d x‖ ∂μ) ≤ B * (e * ∫ x in S, p x ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul]
    apply setIntegral_mono_on hd.norm.integrableOn ((hp.const_mul e).const_mul B) hS
    intro x hx
    rw [show ‖d x‖ = ‖w x‖ * ‖f x - g x‖ from norm_mul _ _]
    exact mul_le_mul (hwB x) (h x hx) (norm_nonneg _) hB
  have hOutside : (∫ x in Sᶜ, ‖d x‖ ∂μ) ≤ B * (∫ x in Sᶜ, ‖f x‖ + ‖g x‖ ∂μ) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hd.norm.integrableOn ((hf.norm.add hg.norm).const_mul B).integrableOn hS.compl
    intro x _
    rw [show ‖d x‖ = ‖w x‖ * ‖f x - g x‖ from norm_mul _ _]
    exact mul_le_mul (hwB x) (norm_sub_le _ _) (norm_nonneg _) hB
  have hDifference : ((∫ x, w x * f x ∂μ) - ∫ x, w x * g x ∂μ) = ∫ x, d x ∂μ := by
    rw [← integral_sub (hf.bdd_mul hw hBound) (hg.bdd_mul hw hBound)]
    simp only [d, mul_sub]
  rw [hDifference]
  refine (norm_integral_le_integral_norm d).trans ?_
  rw [← integral_add_compl hS hd.norm, mul_add]
  exact add_le_add hChart hOutside

theorem tendsto_integral_mul_sub_zero_of_common_chart {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] (μ : ∀ n, Measure (X n)) (w f g : ∀ n, X n → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ n, AEStronglyMeasurable (w n) (μ n))
    (hwB : ∀ n x, ‖w n x‖ ≤ B) (hf : ∀ n, Integrable (f n) (μ n)) (hg : ∀ n, Integrable (g n) (μ n))
    (h : ∀ η > 0, ∀ᶠ n in atTop, ∃ (S : Set (X n)) (p : X n → ℝ) (e : ℝ),
      MeasurableSet S ∧ IntegrableOn p S (μ n) ∧
      (∀ x ∈ S, ‖f n x - g n x‖ ≤ e * p x) ∧
      e * (∫ x in S, p x ∂μ n) + (∫ x in Sᶜ, ‖f n x‖ + ‖g n x‖ ∂μ n) ≤ η) :
    Tendsto (fun n => (∫ x, w n x * f n x ∂μ n) - ∫ x, w n x * g n x ∂μ n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  rw [← eventually_atTop]
  have hB₁ : 0 < B + 1 := by positivity
  let η := ε / (B + 1)
  have hη : 0 < η := div_pos hε hB₁
  filter_upwards [h η hη] with n hn
  obtain ⟨S, p, e, hS, hp, hChart, hErr⟩ := hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine ((norm_integral_mul_sub_le_of_common_chart (μ n) S hS (w n) (f n) (g n) p
    (hw n) hB (hwB n) (hf n) (hg n) hp hChart).trans (mul_le_mul_of_nonneg_left hErr hB)).trans_lt ?_
  calc
    B * η < (B + 1) * η := mul_lt_mul_of_pos_right (lt_add_one B) hη
    _ = ε := by unfold η; field_simp

end NHBandPoisson
