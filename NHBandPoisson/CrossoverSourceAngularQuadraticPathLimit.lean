module

public import NHBandPoisson.CrossoverSourceAngularPathLimit
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! The quadratic angular trace after exact radial integration has
the continuum orbital average whenever the angular inverse is near one. -/

@[expose] public noncomputable section

open Matrix Filter Set MeasureTheory
open scoped Matrix.Norms.Elementwise Topology Uniformity

namespace NHBandPoisson

theorem tendsto_crossoverGrid_variableComplexAverage
    {l : ℕ → ℕ} (hL : Tendsto l atTop atTop)
    (f : C(unitInterval, ℂ)) (g : ∀ j, Fin (l j + 1) → ℂ)
    (hGrid : ∀ η > 0, ∀ᶠ j in atTop, ∀ i,
      ‖g j i - f (crossoverGridEndpoint (l j) i.castSucc)‖ ≤ η) :
    Tendsto (fun j ↦ (∑ i, g j i) / ((l j + 1 : ℕ) : ℂ))
      atTop (𝓝 (∫ s : ℝ in (0 : ℝ)..1, f (projIcc 0 1 zero_le_one s))) := by
  have hErr : Tendsto (fun j ↦ ‖(∑ i : Fin (l j + 1),
      (g j i - f (crossoverGridEndpoint (l j) i.castSucc))) / ((l j + 1 : ℕ) : ℂ)‖)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hGrid (ε / 2) (by positivity)] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_div, Complex.norm_natCast]
    refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hj i)) (Nat.cast_nonneg _)).trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀]
    · linarith
    · positivity
  have h := (tendsto_zero_iff_norm_tendsto_zero.mpr hErr).add
    ((tendsto_crossoverGrid_complex_leftAverage_integral f).comp hL)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards with j
  simp only [Function.comp_apply, ← Nat.cast_succ, Finset.sum_sub_distrib, sub_div, sub_add_cancel]

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem tendsto_crossoverRingAngularQuadraticAverage {l : ℕ → ℕ}
    (hL : Tendsto l atTop atTop) (D : M)
    (Y : ∀ j, Fin (l j + 1) → U) (u : C(unitInterval, U))
    (hGrid : ∀ η > 0, ∀ᶠ j in atTop, ∀ i,
      ‖(Y j i).val - (u (crossoverGridEndpoint (l j) i.castSucc)).val‖ ≤ η)
    (hInv : ∀ η > 0, ∀ᶠ j in atTop, ∀ i,
      ‖(ginibreRingRadialAngularFactor (Y j) i)⁻¹ - (1 : M)‖ ≤ η) :
    Tendsto (fun j ↦ (∑ i, (ginibreConjugatedSource D (Y j i) *
      (ginibreRingRadialAngularFactor (Y j) i)⁻¹ * Dᴴ).trace) / ((l j + 1 : ℕ) : ℂ))
      atTop (𝓝 (∫ s : ℝ in (0 : ℝ)..1,
        ((u (projIcc 0 1 zero_le_one s)).valᴴ * D * (u (projIcc 0 1 zero_le_one s)).val * Dᴴ).trace)) := by
  let trace (A : M × M) := (A.1ᴴ * D * A.1 * A.2 * Dᴴ).trace
  have hTrace : Continuous trace :=
    (((((continuous_fst.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
      continuous_fst).matrix_mul continuous_snd).matrix_mul continuous_const).matrix_trace)
  let γ (s : unitInterval) := ((u s).val, (1 : M))
  have hγ : Continuous γ := (continuous_subtype_val.comp u.continuous).prodMk continuous_const
  have hK : IsCompact (range γ) := isCompact_range hγ
  let f : C(unitInterval, ℂ) := ⟨trace ∘ γ, hTrace.comp hγ⟩
  have hF (s : unitInterval) :
      f s = ((u s).valᴴ * D * (u s).val * Dᴴ).trace := by
    change ((((u s).valᴴ * D * (u s).val) * 1) * Dᴴ).trace = _
    rw [Matrix.mul_one]
  let g (j : ℕ) (i : Fin (l j + 1)) :=
    (ginibreConjugatedSource D (Y j i) * (ginibreRingRadialAngularFactor (Y j) i)⁻¹ * Dᴴ).trace
  have hNear (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ i,
      ‖g j i - f (crossoverGridEndpoint (l j) i.castSucc)‖ ≤ ε := by
    have hUniform := hK.uniformContinuousAt_of_continuousAt trace (fun _ _ ↦ hTrace.continuousAt)
      (Metric.dist_mem_uniformity hε)
    obtain ⟨δ, hδ, hU⟩ := Metric.mem_uniformity_dist.mp hUniform
    filter_upwards [hGrid (δ / 2) (half_pos hδ), hInv (δ / 2) (half_pos hδ)] with j hY hΓ
    intro i
    let s := crossoverGridEndpoint (l j) i.castSucc
    let β := ((Y j i).val, (ginibreRingRadialAngularFactor (Y j) i)⁻¹)
    have hDist : dist (γ s) β < δ := by
      change max (dist (u s).val (Y j i).val)
        (dist (1 : M) (ginibreRingRadialAngularFactor (Y j) i)⁻¹) < δ
      rw [max_lt_iff, dist_comm (u s).val, dist_comm (1 : M), dist_eq_norm, dist_eq_norm]
      exact ⟨(hY i).trans_lt (half_lt_self hδ), (hΓ i).trans_lt (half_lt_self hδ)⟩
    have h := (hU hDist) (mem_range_self s)
    change dist (f s) (g j i) < ε at h
    rw [dist_comm, dist_eq_norm] at h
    exact h.le
  have h := tendsto_crossoverGrid_variableComplexAverage hL f g hNear
  simp_rw [hF] at h
  exact h

end NHBandPoisson
