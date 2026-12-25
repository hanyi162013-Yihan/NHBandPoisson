module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field

/-! The actual critical size scaling gives the two coefficients of
the translated source exponent. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_crossoverSource_microscopic_scales
    (k : ℕ) (L W : ℕ → ℝ) (hL : ∀ j, 0 < L j) (hW : ∀ j, 0 < W j)
    (hWide : Tendsto W atTop atTop) {τ : ℝ} (hτ : 0 < τ)
    (hRatio : Tendsto (fun j ↦ L j / W j) atTop (𝓝 τ)) :
    let ε j := (Real.sqrt (W j * L j))⁻¹
    Tendsto (fun j ↦ (W j - (k : ℝ)) * ε j) atTop (𝓝 (Real.sqrt τ)⁻¹) ∧
      Tendsto (fun j ↦ (W j - (k : ℝ)) * (ε j)^2 * L j) atTop (𝓝 1) := by
  intro ε
  have hOne : Tendsto (fun j ↦ 1 - (k : ℝ) / W j) atTop (𝓝 1) := by
    have h := ((tendsto_inv_atTop_zero.comp hWide).const_mul (k : ℝ)).const_sub 1
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero, sub_zero] using h
  have hWε : Tendsto (fun j ↦ W j * ε j) atTop (𝓝 (Real.sqrt τ)⁻¹) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hRatio).inv₀ (Real.sqrt_pos.mpr hτ).ne'
    apply h.congr
    intro j
    change (Real.sqrt (L j / W j))⁻¹ = W j * (Real.sqrt (W j * L j))⁻¹
    rw [Real.sqrt_div (hL j).le, Real.sqrt_mul (hW j).le, inv_div]
    have hW' : 0 < Real.sqrt (W j) := Real.sqrt_pos.mpr (hW j)
    have hL' : 0 < Real.sqrt (L j) := Real.sqrt_pos.mpr (hL j)
    field_simp [hW'.ne', hL'.ne']
    exact Real.sq_sqrt (hW j).le
  constructor
  · have h := hOne.mul hWε
    rw [one_mul] at h
    apply h.congr
    intro j
    field_simp [(hW j).ne']
  · apply hOne.congr
    intro j
    have hε : (ε j)^2 = (W j * L j)⁻¹ := by
      unfold ε
      rw [inv_pow, Real.sq_sqrt (mul_nonneg (hW j).le (hL j).le)]
    rw [hε]
    field_simp [(hW j).ne', (hL j).ne']

end NHBandPoisson
