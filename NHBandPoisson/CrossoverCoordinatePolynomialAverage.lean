module

public import NHBandPoisson.CrossoverCoordinateMonomialVariance
public import Mathlib.Topology.Algebra.Order.Field

/-! A uniformly summable polynomial expansion of the centered local
observables has a vanishing average at crossover scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 3800000 in
theorem tendsto_integral_sq_crossoverCoordinatePolynomialAverage_zero
    {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ} {K : ℕ→Type*}
    (L : ℕ→ℕ) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    {τ C : ℝ} (hRatio : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ))
    (B : ∀ n,Finset (K n)) (e : ∀ n,Equiv.Perm (Fin (L n)))
    (a : ∀ n,K n→Fin d→ℕ) (u : ∀ n,K n→Fin d→I) (c : ∀ n,K n→ℝ)
    (hBound : ∀ᶠ n in atTop,(∑ b∈B n,|c n b|)≤C) :
    Tendsto (fun n ↦ ∫ x : Fin (L n)×I→ℝ,
      ((∑ b∈B n,c n b*(∑ j : Fin (L n),crossoverCoordinateCenteredMonomial (e n) (a n b) (u n b) j x))/W n)^2
      ∂Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)) atTop (𝓝 0) := by
  let M (n : ℕ) (x : Fin (L n)×I→ℝ) := ∑ b∈B n,c n b*(∑ j : Fin (L n),
    crossoverCoordinateCenteredMonomial (e n) (a n b) (u n b) j x)
  let D := crossoverCyclicMonomialVarianceBound d*C^2
  let f (n : ℕ) := (L n:ℝ)/W n^2*D
  have hf : Tendsto f atTop (𝓝 0) := by
    have h := (hRatio.mul (tendsto_inv_atTop_zero.comp hW)).const_mul D
    simp only [mul_zero,zero_mul] at h
    refine h.congr fun n ↦ ?_
    simp only [f,Function.comp_def,div_eq_mul_inv,inv_pow]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (Eventually.of_forall fun n ↦ integral_nonneg (fun _ ↦ sq_nonneg _)) ?_
  filter_upwards [hBound] with n hn
  have hv := integral_sq_crossoverCoordinateMonomialSum_le (B n) (e n) (a n) (u n) (c n) Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin] at hv
  change (∫ x : Fin (L n)×I→ℝ,(M n x/W n)^2 ∂Measure.pi (fun _ ↦ gaussianReal 0 1))≤f n
  simp_rw [div_pow,div_eq_mul_inv,integral_mul_const]
  unfold f D
  have hCoeff : (∑ b∈B n,|c n b|)^2≤C^2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hn 2
  calc
    _ ≤ ((L n:ℝ)*crossoverCyclicMonomialVarianceBound d*C^2)*(W n^2)⁻¹ :=
      mul_le_mul_of_nonneg_right (hv.trans
        (mul_le_mul_of_nonneg_left hCoeff (mul_nonneg (Nat.cast_nonneg _) (crossoverCyclicMonomialVarianceBound_nonneg d))))
        (inv_nonneg.mpr (sq_nonneg _))
    _ = _ := by ring

end NHBandPoisson
