module

public import NHBandPoisson.CrossoverSpatialOrdinaryDefectMass
public import NHBandPoisson.CrossoverSpatialJointDefectBudget

/-! The absolute ordinary contribution with the defect polynomial
and a fixed angular energy insertion vanishes in the spatial regime. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ

set_option maxHeartbeats 8200000 in
theorem exists_tendsto_crossoverSpatialOrdinaryDefectWeightedMass (k p : ℕ)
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
      Tendsto (fun n => crossoverSpatialOrdinaryDefectWeightedMass k (l n) (W n) p (z n)
        r ρ q (B*(1+(l n+1:ℝ))^2) G (g n)) atTop (𝓝 0) := by
  obtain ⟨α,hα,HMixed⟩ := exists_tendsto_crossoverSpatialMixedDefectWeightedMass k p hr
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
  have hMix := HDefect l W hW hL hAspect Δ hΔ t ht g hg hG₀ hGsq
  let C := ENNReal.ofReal (Real.exp ((4*(k+1:ℝ)^2+(k+1:ℝ))*M))
  have hUpper : Tendsto (fun n => C*crossoverSpatialMixedDefectWeightedMass k (l n) (W n) p (Δ n)
      r (A n) (t n) (c-σ) q G (g n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := C) hMix (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (.of_forall fun _ => bot_le) ?_
  have hCost := eventually_crossoverAngularDefectPolynomial_le_exp (k+1) p
    (B := B) (D := H) (σ := σ) (r := ρ) (s := r) hB hσ hρ hr.le W l hW hAspect
  filter_upwards [hCost,hWp,hL,hz,hScale,heBound] with n hKn hWn hLn hzn hSn hen
  have hW₁ : (1:ℝ) ≤ W n := by exact_mod_cast (show 1 ≤ W n by omega)
  have heQ : (e n)^2 ≤ M := hen.trans (div_le_self hM hW₁)
  have hc₀ : c ≤ a := min_le_left _ _
  have hFin := crossoverSpatialOrdinaryDefectWeightedMass_le_mixed (p := p) (G := G) hLn hWn (z n)
    hzn.1 hzn.2 heQ (show 0 ≤ A n by unfold A; positivity) hr.le hr₁ hρ.le hqρ hq₁
    hc.le hc₀ hσ.le hKn (g n) (hg n)
  refine hFin.trans (mul_le_mul' ?_ le_rfl)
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

set_option maxHeartbeats 8200000 in
theorem exists_tendsto_crossoverSpatialOrdinaryDefectMass (k p : ℕ)
    {r ρ H B G M : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1/2) (hρ : 0 < ρ)
    (hH : 0 < H) (hB : 0 ≤ B) (hG : 0 ≤ G) (hM : 0 ≤ M) :
    ∃ q > 0, q ≤ ρ^2 ∧
      ∀ (l W : ℕ → ℕ), Tendsto W atTop atTop →
      (∀ᶠ n in atTop, 3 ≤ l n+1) →
      (∀ᶠ n in atTop, (l n+1:ℝ) ≤ H*W n) →
      ∀ (e : ℕ → ℝ) (z : (n : ℕ) → J[l n] → F[k] → ℂ),
      (∀ᶠ n in atTop, 0 ≤ e n ∧ ∀ i j, ‖z n i j‖ ≤ e n) →
      (∀ᶠ n in atTop, (W n:ℝ)*(l n+1:ℝ)*(e n)^2 ≤ M) →
      Tendsto (fun n => crossoverSpatialOrdinaryDefectMass k (l n) (W n) p (z n)
        r ρ q (B*(1+(l n+1:ℝ))^2) G) atTop (𝓝 0) := by
  obtain ⟨q,hq,hqρ,H₀⟩ := exists_tendsto_crossoverSpatialOrdinaryDefectWeightedMass k p hr hr₁ hρ hH hB hG hM
  refine ⟨q,hq,hqρ,?_⟩
  intro l W hW hL hAspect e z hz hScale
  have hMom : ∀ᶠ n in atTop,
      (∫⁻ _ : J[l n] → M[k], (1:ℝ≥0∞)^2 ∂Measure.pi (fun _ : J[l n] =>
        (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)).map (fun R => R-(((e n)^2:ℝ):ℂ) • (1:M[k])))) ≤ 1 := by
    apply Eventually.of_forall
    intro n
    let ν := (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)).map (fun R => R-(((e n)^2:ℝ):ℂ) • (1:M[k]))
    let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
      isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) (W n)
    let _ : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff (continuous_id.sub continuous_const).measurable.aemeasurable).mpr
        inferInstance
    change (∫⁻ _ : J[l n] → M[k], (1:ℝ≥0∞)^2 ∂Measure.pi (fun _ => ν)) ≤ 1
    simp
  simpa only [crossoverSpatialOrdinaryDefectWeightedMass_one] using
    H₀ l W hW hL hAspect e z hz hScale (fun _ _ => 1) (fun _ => measurable_const) ENNReal.one_ne_top hMom

end NHBandPoisson
