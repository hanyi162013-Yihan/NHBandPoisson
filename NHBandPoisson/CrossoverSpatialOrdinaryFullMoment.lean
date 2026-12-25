module

public import NHBandPoisson.CrossoverSpatialMixedFullMoment
public import NHBandPoisson.CrossoverSpatialOrdinaryRadialEnergyLimit

/-! The ordinary spatial flag factor retains a polynomial bound
when the positive frame already supplies the defect suppression. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped BigOperators ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ

set_option maxHeartbeats 8200000 in
theorem exists_crossoverSpatialOrdinaryFullWeightedMass_le_widthPow (k p : ℕ)
    {r ρ H B G M : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1/2) (hρ : 0 < ρ)
    (hH : 0 < H) (hB : 0 ≤ B) (hG : 0 ≤ G) (hM : 0 ≤ M) :
    ∃ q > 0, q ≤ ρ^2 ∧
      ∀ (l W : ℕ → ℕ), Tendsto W atTop atTop →
      (∀ᶠ n in atTop, 3 ≤ l n+1) →
      (∀ᶠ n in atTop, (l n+1:ℝ) ≤ H*W n) →
      ∀ (e : ℕ → ℝ) (z : (n : ℕ) → J[l n] → F[k] → ℂ),
      (∀ᶠ n in atTop, 0 ≤ e n ∧ ∀ i j, ‖z n i j‖ ≤ e n) →
      (∀ᶠ n in atTop, (W n:ℝ)*(l n+1:ℝ)*(e n)^2 ≤ M) →
      let Δ n := (((e n)^2:ℝ):ℂ) • (1:M[k])
      let μ n := Measure.pi (fun _ : J[l n] =>
        (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)).map (fun R => R-Δ n))
      ∀ (g : (n : ℕ) → (J[l n] → M[k]) → ℝ≥0∞), (∀ n, Measurable (g n)) →
      ∀ {G₀ : ℝ≥0∞}, G₀ ≠ ⊤ → (∀ᶠ n in atTop, (∫⁻ R, g n R^2 ∂μ n) ≤ G₀) →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n in atTop,
        crossoverSpatialOrdinaryFullWeightedMass k (l n) (W n) p (z n)
          r ρ q (B*(1+(l n+1:ℝ))^2) G (g n) ≤
          C*ENNReal.ofReal ((W n:ℝ)^Fintype.card K[k]) := by
  obtain ⟨α,hα,HMixed⟩ := exists_crossoverSpatialMixedFullWeightedMass_le_widthPow k p hr
  let P := 8*(k+1:ℝ)^2
  let a := ((1/2)/(1/2+M))^(k+1)*Real.exp (-P/18)/18
  let c := min a (α/P)
  let σ := c/2
  let qMax := min (ρ^2) ((3/4:ℝ)^2)
  have hP : 0 < P := by unfold P; positivity
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := lt_min ha (div_pos hα hP)
  have hσ : 0 < σ := half_pos hc
  have hcσ : 0 < c-σ := by unfold σ; linarith
  have hqMax : 0 < qMax := lt_min (sq_pos_of_pos hρ) (by norm_num)
  obtain ⟨q,hq,hqMax',HDefect⟩ := HMixed hcσ hG hH hB hqMax
  have hqρ : q ≤ ρ^2 := hqMax'.trans (min_le_left _ _)
  have hq₁ : q ≤ (3/4:ℝ)^2 := hqMax'.trans (min_le_right _ _)
  refine ⟨q,hq,hqρ,?_⟩
  intro l W hW hL hAspect e z hz hScale Δ μ g hg G₀ hG₀ hGsq
  let w n := W n-(k+1)
  let A n := B*(1+(l n+1:ℝ))^2
  let t n := c*(w n:ℝ)*P
  have hWp : ∀ᶠ n in atTop, k+1 ≤ W n := hW.eventually_ge_atTop _
  have hWReal : Tendsto (fun n => (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have ht : ∀ᶠ n in atTop, t n ≤ α*W n := by
    apply Eventually.of_forall
    intro n
    have hC : c*P ≤ α := (le_div_iff₀ hP).mp (min_le_right _ _)
    have hw' : (w n:ℝ) ≤ W n := by unfold w; exact_mod_cast Nat.sub_le (W n) (k+1)
    calc
      _ = (c*P)*(w n:ℝ) := by unfold t; ring
      _ ≤ α*(W n:ℝ) := mul_le_mul hC hw' (by positivity) hα.le
  have heBound : ∀ᶠ n in atTop, (e n)^2 ≤ M/(W n:ℝ) := by
    filter_upwards [hScale,hW.eventually_ge_atTop 1] with n hS hW₁
    have hW₀ : 0 < (W n:ℝ) := by exact_mod_cast (show 0 < W n by omega)
    have hL₁ : (1:ℝ) ≤ (l n+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hU := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL₁ hW₀.le) (sq_nonneg (e n))
    exact (le_div_iff₀ hW₀).mpr (by simpa only [mul_one,mul_comm] using hU.trans hS)
  have hSq : Tendsto (fun n => (e n)^2) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp hWReal).const_mul M)
    have h' : Tendsto (fun n => M/(W n:ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,mul_zero,div_eq_mul_inv] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
      (.of_forall fun _ => sq_nonneg _) heBound
  have hΔ : Tendsto Δ atTop (𝓝 0) := by
    have hC : Tendsto (fun n => (((e n)^2:ℝ):ℂ)) atTop (𝓝 (0:ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp hSq
      change Tendsto (fun n => (((e n)^2:ℝ):ℂ)) atTop (𝓝 (((0:ℝ):ℂ))) at h
      simpa only [Complex.ofReal_zero] using h
    simpa only [Δ,zero_smul] using hC.smul (tendsto_const_nhds (x := (1:M[k])))
  obtain ⟨C₀,hC₀,hMix⟩ := HDefect l W hW hL hAspect Δ hΔ t ht g hg hG₀ hGsq
  let C := ENNReal.ofReal (Real.exp ((4*(k+1:ℝ)^2+(k+1:ℝ))*M))
  refine ⟨C*C₀,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₀,?_⟩
  have hCost := eventually_crossoverAngularDefectPolynomial_le_exp (k+1) p
    (B := B) (D := H) (σ := σ) (r := ρ) (s := r) hB hσ hρ hr.le W l hW hAspect
  filter_upwards [hCost,hWp,hL,hz,hScale,heBound,hMix] with n hKn hWn hLn hzn hSn hen hMixn
  have hW₁ : (1:ℝ) ≤ W n := by exact_mod_cast (show 1 ≤ W n by omega)
  have heQ : (e n)^2 ≤ M := hen.trans (div_le_self hM hW₁)
  have hc₀ : c ≤ a := min_le_left _ _
  have hFin := crossoverSpatialOrdinaryFullWeightedMass_le_mixed (p := p) (G := G) hLn hWn (z n)
    hzn.1 hzn.2 heQ (show 0 ≤ A n by unfold A; positivity) hr.le hr₁ hρ.le hqρ hq₁
    hc.le hc₀ hσ.le hKn (g n) (hg n)
  refine hFin.trans ((mul_le_mul' ?_ hMixn).trans_eq (mul_assoc _ _ _).symm)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hw' : (w n:ℝ) ≤ W n := by unfold w; exact_mod_cast Nat.sub_le (W n) (k+1)
  have hGood : (l n+1:ℝ)*(w n:ℝ)*(e n)^2 ≤ M := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ (l n+1:ℝ)))
      (sq_nonneg (e n))
    exact h.trans (by linarith only [hSn, mul_comm (W n:ℝ) (l n+1:ℝ)])
  have h₁ := mul_le_mul_of_nonneg_left hGood (by positivity : 0 ≤ 4*(k+1:ℝ)^2)
  have h₂ := mul_le_mul_of_nonneg_left hSn (by positivity : 0 ≤ (k+1:ℝ))
  change 4*(k+1:ℝ)^2*((l n+1:ℝ)*(w n:ℝ)*(e n)^2) +
    (l n+1:ℝ)*(W n:ℝ)*(k+1:ℝ)*(e n)^2 ≤ (4*(k+1:ℝ)^2+(k+1:ℝ))*M
  nlinarith only [h₁,h₂]

set_option maxHeartbeats 7600000 in
theorem exists_crossoverSpatialOrdinaryFullMass_with_radialEnergy_le_widthPow (k p : ℕ)
    {r ρ H B G M A C : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1/2) (hρ : 0 < ρ)
    (hH : 0 < H) (hB : 0 ≤ B) (hG : 0 ≤ G) (hM : 0 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ q > 0, q ≤ ρ^2 ∧
      ∀ (l W : ℕ → ℕ), Tendsto W atTop atTop →
      (∀ᶠ n in atTop, 3 ≤ l n+1) → (∀ᶠ n in atTop, (l n+1:ℝ) ≤ H*W n) →
      ∀ (e : ℕ → ℝ) (z : (n : ℕ) → J[l n] → F[k] → ℂ),
      (∀ᶠ n in atTop, 0 ≤ e n ∧ ∀ i j, ‖z n i j‖ ≤ e n) →
      (∀ᶠ n in atTop, (W n:ℝ)*(l n+1:ℝ)*(e n)^2 ≤ M) →
      ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ᶠ n in atTop,
        crossoverSpatialOrdinaryFullWeightedMass k (l n) (W n) p (z n)
          r ρ q (B*(1+(l n+1:ℝ))^2) G (crossoverShiftedWishartRadialEnergyWeight r A C) ≤
          D*ENNReal.ofReal ((W n:ℝ)^Fintype.card K[k]) := by
  obtain ⟨q,hq,hqρ,HDefect⟩ :=
    exists_crossoverSpatialOrdinaryFullWeightedMass_le_widthPow k p hr hr₁ hρ hH hB hG hM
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
