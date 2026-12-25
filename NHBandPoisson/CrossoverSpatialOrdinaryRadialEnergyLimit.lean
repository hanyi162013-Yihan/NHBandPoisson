module

public import NHBandPoisson.CrossoverSpatialOrdinaryDefectLimit
public import NHBandPoisson.CrossoverShiftedWishartClippedMoments

/-! The weighted ordinary defect integral permits the radial trace
and operator energy bound from the spatial special determinant. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped ENNReal Topology BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ

set_option maxHeartbeats 7600000 in
theorem exists_tendsto_crossoverSpatialOrdinaryDefectMass_with_radialEnergy (k p : ℕ)
    {r ρ H B G M A C : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1/2) (hρ : 0 < ρ)
    (hH : 0 < H) (hB : 0 ≤ B) (hG : 0 ≤ G) (hM : 0 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ q > 0, q ≤ ρ^2 ∧
      ∀ (l W : ℕ → ℕ), Tendsto W atTop atTop →
      (∀ᶠ n in atTop, 3 ≤ l n+1) → (∀ᶠ n in atTop, (l n+1:ℝ) ≤ H*W n) →
      ∀ (e : ℕ → ℝ) (z : (n : ℕ) → J[l n] → F[k] → ℂ),
      (∀ᶠ n in atTop, 0 ≤ e n ∧ ∀ i j, ‖z n i j‖ ≤ e n) →
      (∀ᶠ n in atTop, (W n:ℝ)*(l n+1:ℝ)*(e n)^2 ≤ M) →
      Tendsto (fun n => crossoverSpatialOrdinaryDefectWeightedMass k (l n) (W n) p (z n)
        r ρ q (B*(1+(l n+1:ℝ))^2) G (crossoverShiftedWishartRadialEnergyWeight r A C)) atTop (𝓝 0) := by
  obtain ⟨q,hq,hqρ,HDefect⟩ :=
    exists_tendsto_crossoverSpatialOrdinaryDefectWeightedMass k p hr hr₁ hρ hH hB hG hM
  refine ⟨q,hq,hqρ,?_⟩
  intro l W hW hL hAspect e z hz hScale
  let S := (k+1:ℝ)*M+M^2
  obtain ⟨W₀,K,hK,HM⟩ := exists_lintegral_crossoverShiftedWishartRadialEnergyWeight_le
    (k+1) (Nat.succ_pos k) hr (A := 2*A) (B := 2*C) (H := H) (S := S) (by positivity) (by positivity)
  let Δ (n : ℕ) := (((e n)^2:ℝ):ℂ) • (1:M[k])
  let μ n := Measure.pi (fun _ : J[l n] =>
    (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)).map (fun R => R-Δ n))
  let g (n : ℕ) (R : J[l n] → M[k]) := crossoverShiftedWishartRadialEnergyWeight r A C R
  have hg (n : ℕ) : Measurable (g n) := measurable_crossoverShiftedWishartRadialEnergyWeight r A C
  have hNorm (n : ℕ) : ‖Δ n‖ = (e n)^2 := by
    unfold Δ
    rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hTrace (n : ℕ) : (Δ n).trace.re = (k+1:ℝ)*(e n)^2 := by
    unfold Δ
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_add,Nat.cast_one]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.natCast_re, Complex.one_re, mul_zero, sub_zero, mul_comm]
  have hWidth : Tendsto (fun n => (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hLim : Tendsto (fun n => M/(W n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
      ((tendsto_inv_atTop_zero.comp hWidth).const_mul M)
  have hMoment : ∀ᶠ n in atTop, (∫⁻ R, g n R^2 ∂μ n) ≤ K := by
    filter_upwards [hScale,hAspect,hW.eventually_ge_atTop W₀,hW.eventually_ge_atTop 1,
      hLim.eventually_lt_const (half_pos hr)] with n hs hAn hWn hW₁ hSmall
    have hWreal : 0 < (W n:ℝ) := by exact_mod_cast (show 0 < W n by omega)
    have hWone : (1:ℝ) ≤ W n := by exact_mod_cast hW₁
    have hLone : (1:ℝ) ≤ (l n+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have he₁ : (l n+1:ℝ)*(e n)^2 ≤ M/(W n:ℝ) := by
      apply (le_div_iff₀ hWreal).mpr
      rw [show (l n+1:ℝ)*(e n)^2*(W n:ℝ) = (W n:ℝ)*(l n+1:ℝ)*(e n)^2 by ring]
      exact hs
    have he₂ : (e n)^2 ≤ M/(W n:ℝ) :=
      (le_mul_of_one_le_left (sq_nonneg _) hLone).trans he₁
    have hΔ : ‖Δ n‖ ≤ r/2 := by rw [hNorm]; exact he₂.trans hSmall.le
    have he₃ := he₁.trans (div_le_self hM hWone)
    have he₄ := he₂.trans (div_le_self hM hWone)
    have hT : (l n+1:ℝ)*|(Δ n).trace.re| ≤ S := by
      rw [hTrace,abs_of_nonneg (by positivity),mul_left_comm]
      exact (mul_le_mul_of_nonneg_left he₃ (by positivity)).trans (le_add_of_nonneg_right (sq_nonneg M))
    have hE : (l n+1:ℝ)*‖Δ n‖^2 ≤ S := by
      rw [hNorm, pow_two, ← mul_assoc]
      exact (mul_le_mul he₃ he₄ (sq_nonneg _) hM).trans (by unfold S; linarith only [show 0 ≤ (k+1:ℝ)*M by positivity])
    have hAspect' := (div_le_iff₀ hWreal).mpr hAn
    have hI := HM hWn hAspect' (Δ n) hΔ hT hE
    have hSq (R : J[l n] → M[k]) :
        g n R^2 = crossoverShiftedWishartRadialEnergyWeight r (2*A) (2*C) R := by
      unfold g crossoverShiftedWishartRadialEnergyWeight
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
      norm_num
      congr 2
      ring
    simp_rw [hSq]
    exact hI
  exact HDefect l W hW hL hAspect e z hz hScale g hg hK hMoment

end NHBandPoisson
