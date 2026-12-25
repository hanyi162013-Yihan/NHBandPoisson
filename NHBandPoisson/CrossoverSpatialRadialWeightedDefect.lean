module

public import NHBandPoisson.CrossoverSpatialRadialDefectPrefactors

/-! Square-integrable radial insertions preserve the shifted Wishart
defect bounds after a smaller fixed share of the radial tail is used. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Matrix
open scoped ENNReal Topology BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "J[" l "]" => Fin (l+1)

theorem crossoverWishartRadiusDefectWeightWithPenalty_sq {k p : ℕ}
    (r H t : ℝ) (hH : 0 ≤ H) (R : M[k]) :
    crossoverWishartRadiusDefectWeightWithPenalty r H t p R ^ 2 =
      crossoverWishartRadiusDefectWeightWithPenalty r H (2*t) (p*2) R := by
  unfold crossoverWishartRadiusDefectWeightWithPenalty
  split_ifs
  · rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.exp_nat_mul, ← pow_mul]
    norm_num
  · exact one_pow _

private theorem lintegral_crossoverRadial_cauchySchwarz {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x*g x ∂μ) ≤ (∫⁻ x, f x^2 ∂μ)^(1/2:ℝ) * (∫⁻ x, g x^2 ∂μ)^(1/2:ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  have hp (b : ℝ≥0∞) : b^(2:ℝ) = b^2 := ENNReal.rpow_natCast _ 2
  simpa only [Pi.mul_apply, hp, one_div] using h

set_option maxHeartbeats 8700000 in
theorem exists_crossoverSpatialRadialWeightedDefect (k p d : ℕ) (hk : 0 < k)
    {r : ℝ} (hr : 0 < r) :
    ∃ α > 0, ∀ {B D K : ℝ}, 0 ≤ B → 0 ≤ D → 1 ≤ K →
    ∀ (l W : ℕ → ℕ), Tendsto W atTop atTop →
    (∀ᶠ n in atTop, (l n+1:ℝ) ≤ D*W n) →
    ∀ (Δ : ℕ → M[k]), Tendsto Δ atTop (𝓝 0) → ∀ t : ℕ → ℝ,
    (∀ᶠ n in atTop, t n ≤ α*W n) →
    let ν n := (ginibreScaledWishartLaw (W n:ℝ) (W n) k).map (fun R => R-Δ n)
    let μ n := Measure.pi (fun _ : J[l n] => ν n)
    let f (n : ℕ) (R : J[l n] → M[k]) :=
      (ENNReal.ofReal K)^(crossoverWishartRadiusDefectSites r R).card *
        ∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (B*(1+(l n+1:ℝ))^2) (t n) p (R i)
    ∀ (g : (n : ℕ) → (J[l n] → M[k]) → ℝ≥0∞), (∀ n, Measurable (g n)) →
      ∀ {C : ℝ≥0∞}, C ≠ ⊤ → (∀ᶠ n in atTop, (∫⁻ R, g n R ^ 2 ∂μ n) ≤ C) →
      (Tendsto (fun n => ENNReal.ofReal ((W n:ℝ)^d) *
        ∫⁻ R in crossoverWishartRadiusBadSet r, f n R*g n R ∂μ n) atTop (𝓝 0)) ∧
      (∀ᶠ n in atTop, (∫⁻ R, f n R*g n R ∂μ n) ≤ (2:ℝ≥0∞)^(1/2:ℝ)*C^(1/2:ℝ)) := by
  obtain ⟨a,ha,HRad⟩ := exists_crossoverSpatialRadialDefectPrefactors k (p*2) (d*2) hk hr
  let α := a/2
  refine ⟨α,half_pos ha,?_⟩
  intro B D K hB hD hK l W hW hAspect Δ hΔ t ht ν μ f g hg C hC hG
  let E (n : ℕ) : Set (J[l n] → M[k]) := crossoverWishartRadiusBadSet r
  let V n := ENNReal.ofReal ((W n:ℝ)^d)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hs : ∀ᶠ n in atTop, 2*t n ≤ a*W n := by
    filter_upwards [ht] with n hn
    unfold α at hn
    linarith only [hn]
  have hRad := HRad hB hD (one_le_pow₀ hK (n := 2)) l W hW hAspect Δ hΔ (fun n => 2*t n) hs
  let H n := B*(1+(l n+1:ℝ))^2
  have hsq (n : ℕ) (R : J[l n] → M[k]) :
      (ENNReal.ofReal (K^2))^(crossoverWishartRadiusDefectSites r R).card *
          ∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (H n) (2*t n) (p*2) (R i) = f n R^2 := by
    let m := (crossoverWishartRadiusDefectSites r R).card
    have hK' : (ENNReal.ofReal (K^2))^m = ((ENNReal.ofReal K)^m)^2 := by
      rw [ENNReal.ofReal_pow hK₀, ← pow_mul, ← pow_mul, Nat.mul_comm 2]
    unfold f
    rw [mul_pow, ← Finset.prod_pow, hK']
    congr 1
    exact Finset.prod_congr rfl fun i _ =>
      (crossoverWishartRadiusDefectWeightWithPenalty_sq (p := p) r (H n) (t n) (by unfold H; positivity) (R i)).symm
  have hV (n : ℕ) : ENNReal.ofReal ((W n:ℝ)^(d*2)) = V n ^ 2 := by
    unfold V
    rw [pow_mul, ENNReal.ofReal_pow (by positivity)]
  simp only [H] at hsq
  simp_rw [hV, hsq] at hRad
  change (Tendsto (fun n => V n^2*(∫⁻ R in E n, f n R^2 ∂μ n)) atTop (𝓝 0)) ∧
    (∀ᶠ n in atTop, (∫⁻ R, f n R^2 ∂μ n) ≤ 2) at hRad
  have hf (n : ℕ) : Measurable (f n) := by
    have hExp : Real.exp (Real.log K) = K := Real.exp_log (zero_lt_one.trans_le hK)
    have he (R : J[l n] → M[k]) :
        f n R = ∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (H n)
          (t n+Real.log K) p (R i) := by
      rw [prod_crossoverWishartRadiusDefectWeightWithPenalty_add R r (H n) (t n) (Real.log K)
        (by unfold H; positivity), hExp]
    rw [show f n = fun R => ∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (H n)
      (t n+Real.log K) p (R i) from funext he]
    exact Finset.measurable_fun_prod _ fun i _ =>
      (measurable_crossoverWishartRadiusDefectWeightWithPenalty _ _ _ _).comp (measurable_pi_apply i)
  have hHalf : 0 ≤ (1/2:ℝ) := by norm_num
  have hCb : C^(1/2:ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hHalf hC
  constructor
  · have hRpow := (ENNReal.continuous_rpow_const (y := (1/2:ℝ))).tendsto (0:ℝ≥0∞)
    rw [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1/2:ℝ))] at hRpow
    have hRoot := hRpow.comp hRad.1
    have hUpper : Tendsto
        (fun n => (V n^2*(∫⁻ R in E n, f n R^2 ∂μ n))^(1/2:ℝ)*C^(1/2:ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,zero_mul] using
        ENNReal.Tendsto.mul_const hRoot (Or.inr hCb)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [hG] with n hn
    have hCS := lintegral_crossoverRadial_cauchySchwarz ((μ n).restrict (E n)) (hf n) (hg n)
    have hG' : (∫⁻ R in E n, g n R^2 ∂μ n) ≤ C :=
      (setLIntegral_le_lintegral _ _).trans hn
    refine (mul_le_mul' le_rfl (hCS.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hG' hHalf)))).trans_eq ?_
    have hVHalf : (V n^2)^(1/2:ℝ) = V n := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [ENNReal.mul_rpow_of_nonneg _ _ hHalf, hVHalf, mul_assoc]
  · filter_upwards [hG,hRad.2] with n hGn hFn
    exact (lintegral_crossoverRadial_cauchySchwarz (μ n) (hf n) (hg n)).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow hFn hHalf) (ENNReal.rpow_le_rpow hGn hHalf))

end NHBandPoisson
