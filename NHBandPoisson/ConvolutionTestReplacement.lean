module

public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! A uniform one-coordinate test bound survives convolution with
an independent background, and successive bounds can be summed. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology MeasureTheory BigOperators

namespace NHBandPoisson

theorem integral_conv_map_map {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    (μ : Measure Ω) (ν : Measure Ψ) [SFinite ν]
    {X : Ω → ℝ} {Y : Ψ → ℝ} {F : ℝ → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hF : Measurable F) :
    (∫ x, F x ∂((μ.map X) ∗ (ν.map Y))) = ∫ p, F (X p.1+Y p.2) ∂μ.prod ν := by
  have hAdd : Measurable (fun p : ℝ × ℝ ↦ p.1+p.2) := measurable_fst.add measurable_snd
  rw [Measure.conv, Measure.map_prod_map μ ν hX hY, Measure.map_map hAdd (hX.prodMap hY),
    integral_map (hAdd.comp (hX.prodMap hY)).aemeasurable hF.aestronglyMeasurable]
  rfl

theorem abs_integral_conv_sub_le_of_shifted_tests
    (B P Q : Measure ℝ) [IsProbabilityMeasure B] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : ℝ → ℝ} (hF : Measurable F) {K ε : ℝ} (hB : ∀ x, ‖F x‖ ≤ K)
    (h : ∀ s, |(∫ x, F (s+x) ∂P)-(∫ x, F (s+x) ∂Q)| ≤ ε) :
    |(∫ x, F x ∂(B ∗ P))-(∫ x, F x ∂(B ∗ Q))| ≤ ε := by
  let f (s : ℝ) := ∫ x, F (s+x) ∂P
  let g (s : ℝ) := ∫ x, F (s+x) ∂Q
  have hM : Measurable (fun p : ℝ × ℝ ↦ F (p.1+p.2)) := hF.comp (measurable_fst.add measurable_snd)
  have hf : Integrable f B := by
    refine Integrable.of_bound (hM.stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable K (ae_of_all _ fun s ↦ ?_)
    have h := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ fun x ↦ hB (s+x))
    simpa only [probReal_univ, mul_one] using h
  have hg : Integrable g B := by
    refine Integrable.of_bound (hM.stronglyMeasurable.integral_prod_right' (ν := Q)).aestronglyMeasurable K (ae_of_all _ fun s ↦ ?_)
    have h := norm_integral_le_of_norm_le_const (μ := Q) (ae_of_all _ fun x ↦ hB (s+x))
    simpa only [probReal_univ, mul_one] using h
  have hP : Integrable F (B ∗ P) := Integrable.of_bound hF.aestronglyMeasurable K (ae_of_all _ hB)
  have hQ : Integrable F (B ∗ Q) := Integrable.of_bound hF.aestronglyMeasurable K (ae_of_all _ hB)
  rw [integral_conv hP, integral_conv hQ]
  change |(∫ s, f s ∂B)-(∫ s, g s ∂B)| ≤ ε
  rw [← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _s : ℝ, ε ∂B := integral_mono (hf.sub hg).abs (integrable_const _) h
    _ = _ := by simp

theorem abs_sub_limit_le_tsum_step_bounds {f e : ℕ → ℝ} {a : ℝ}
    (hT : Tendsto f atTop (𝓝 a)) (hE : Summable e) (h₀ : ∀ n, 0 ≤ e n)
    (hStep : ∀ n, |f (n+1)-f n| ≤ e n) :
    |a-f 0| ≤ ∑' n, e n := by
  have hFinite (n : ℕ) : |f n-f 0| ≤ ∑ i ∈ Finset.range n, e i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      apply (abs_sub_le _ (f n) _).trans
      exact (add_le_add (hStep n) ih).trans_eq (add_comm _ _)
  exact le_of_tendsto ((hT.sub_const (f 0)).abs)
    (Eventually.of_forall fun n ↦ (hFinite n).trans (hE.sum_le_tsum _ fun k _ ↦ h₀ k))

end NHBandPoisson
