module

public import NHBandPoisson.CrossoverSpatialRadialAngularDefectTail

/-! A remaining share of the shifted Wishart tail absorbs the
polynomial closing-angle volume and the per-radial-site constants. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Matrix
open scoped ENNReal Topology BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "J[" l "]" => Fin (l+1)

theorem prod_crossoverWishartRadiusDefectWeightWithPenalty_add {k l p : ℕ}
    (R : J[l] → M[k]) (r H t v : ℝ) (hH : 0 ≤ H) :
    (∏ i, crossoverWishartRadiusDefectWeightWithPenalty r H (t+v) p (R i)) =
      (ENNReal.ofReal (Real.exp v))^(crossoverWishartRadiusDefectSites r R).card *
        ∏ i, crossoverWishartRadiusDefectWeightWithPenalty r H t p (R i) := by
  simp_rw [prod_crossoverWishartRadiusDefectWeightWithPenalty_eq (p := p) r H _ hH R]
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg (Real.exp_nonneg _) _),
    Real.exp_add, mul_pow]
  congr 1
  ring

theorem measurableSet_crossoverWishartRadiusBadSet_fin {k l : ℕ} (r : ℝ) :
    MeasurableSet (crossoverWishartRadiusBadSet (k := k) (J := J[l]) r) := by
  rw [show crossoverWishartRadiusBadSet (k := k) (J := J[l]) r =
    ⋃ i : J[l], {R : J[l] → M[k] | r < ‖R i - 1‖} by
    ext R
    simp [crossoverWishartRadiusBadSet]]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_lt measurable_const ((continuous_id.sub continuous_const).norm.measurable)).preimage
      (measurable_pi_apply i)

theorem mem_crossoverWishartRadiusBadSet_iff_nonempty {k l : ℕ}
    (r : ℝ) (R : J[l] → M[k]) :
    R ∈ crossoverWishartRadiusBadSet r ↔ (crossoverWishartRadiusDefectSites r R).Nonempty := by
  classical
  simp [crossoverWishartRadiusBadSet, Finset.Nonempty, crossoverWishartRadiusDefectSites,
    crossoverWishartRadiusDefect]

set_option maxHeartbeats 6000000 in
theorem exists_crossoverSpatialRadialDefectPrefactors (k p d : ℕ) (hk : 0 < k)
    {r : ℝ} (hr : 0 < r) :
    ∃ α > 0, ∀ {B D K : ℝ}, 0 ≤ B → 0 ≤ D → 1 ≤ K →
    ∀ (l W : ℕ → ℕ), Tendsto W atTop atTop →
    (∀ᶠ n in atTop, (l n+1:ℝ) ≤ D*W n) →
    ∀ (Δ : ℕ → M[k]), Tendsto Δ atTop (𝓝 0) → ∀ t : ℕ → ℝ,
    (∀ᶠ n in atTop, t n ≤ α*W n) →
    let ν n := (ginibreScaledWishartLaw (W n : ℝ) (W n) k).map (fun R => R - Δ n)
    let μ n := Measure.pi (fun _ : J[l n] => ν n)
    let f (n : ℕ) (R : J[l n] → M[k]) :=
      (ENNReal.ofReal K)^(crossoverWishartRadiusDefectSites r R).card *
        ∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (B*(1+(l n+1:ℝ))^2) (t n) p (R i)
    (Tendsto (fun n => ENNReal.ofReal ((W n:ℝ)^d) *
      ∫⁻ R in crossoverWishartRadiusBadSet r, f n R ∂μ n) atTop (𝓝 0)) ∧
    (∀ᶠ n in atTop, (∫⁻ R, f n R ∂μ n) ≤ 2) := by
  obtain ⟨a,ha,HRad⟩ := exists_tendsto_setLIntegral_crossoverWishartRadiusDefectWeightWithPenalty_shifted_zero
    hk p hr
  let α := a/2
  have hα : 0 < α := half_pos ha
  refine ⟨α,hα,?_⟩
  intro B D K hB hD hK l W hW hAspect Δ hΔ t ht ν μ f
  let H n := B*(1+(l n+1:ℝ))^2
  let v n := α * (W n:ℝ)
  let g (n : ℕ) (R : J[l n] → M[k]) :=
    ∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (H n) (t n+v n) p (R i)
  let E (n : ℕ) : Set (J[l n] → M[k]) := crossoverWishartRadiusBadSet r
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_crossoverWishartRadiusBadSet_fin r
  have hμ (n : ℕ) : IsProbabilityMeasure (μ n) := by
    let h0 := isProbabilityMeasure_ginibreScaledWishartLaw_self k (W n)
    have : IsProbabilityMeasure (ginibreScaledWishartLaw (W n : ℝ) (W n) k) := h0
    have : IsProbabilityMeasure (ν n) :=
      (Measure.isProbabilityMeasure_map_iff (continuous_id.sub continuous_const).measurable.aemeasurable).mpr inferInstance
    unfold μ
    infer_instance
  have hT : ∀ᶠ n in atTop, t n+v n ≤ a*(W n:ℝ) := by
    filter_upwards [ht] with n hn
    unfold v α
    unfold α at hn
    linarith only [hn]
  have hRare : Tendsto (fun n => ∫⁻ R in E n, g n R ∂μ n) atTop (𝓝 0) := by
    have hAspect' : ∀ᶠ n in atTop, (Fintype.card J[l n]:ℝ) ≤ D*W n := by simpa using hAspect
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      HRad hB hD W hW (fun n => J[l n]) hAspect' Δ hΔ (fun n => t n+v n) hT
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hw : Tendsto (fun n => (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hPoly : Tendsto (fun n => K*((W n:ℝ)^d * Real.exp (-v n))) atTop (𝓝 0) := by
    simpa only [v, Real.rpow_natCast, Function.comp_apply, mul_zero, neg_mul] using
      (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d:ℝ) α hα).comp hw).const_mul K)
  have hExp : ∀ᶠ n in atTop, (W n:ℝ)^d*K ≤ Real.exp (v n) := by
    filter_upwards [hPoly.eventually_lt_const zero_lt_one] with n hn
    apply (mul_le_mul_iff_right₀ (Real.exp_pos (-v n))).mp
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simpa only [mul_left_comm,mul_comm,mul_assoc] using hn.le
  have hPoint (n : ℕ) (hW₁ : (1:ℝ) ≤ W n)
      (hExp₁ : (W n:ℝ)^d*K ≤ Real.exp (v n)) (R : J[l n] → M[k]) :
      f n R ≤ g n R ∧
        (R ∈ E n → ENNReal.ofReal ((W n:ℝ)^d) * f n R ≤ g n R) := by
    let S := crossoverWishartRadiusDefectSites r R
    have hWpow : 1 ≤ (W n:ℝ)^d := one_le_pow₀ hW₁
    have hKexp : K ≤ Real.exp (v n) :=
      (le_mul_of_one_le_left hK₀ hWpow).trans hExp₁
    have hSplit : g n R = (ENNReal.ofReal (Real.exp (v n)))^S.card *
        ∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (H n) (t n) p (R i) :=
      prod_crossoverWishartRadiusDefectWeightWithPenalty_add R r (H n) (t n) (v n) (by unfold H; positivity)
    change (ENNReal.ofReal K)^S.card *
        (∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (H n) (t n) p (R i)) ≤ g n R ∧ _
    constructor
    · rw [hSplit]
      exact mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hKexp) _) le_rfl
    · intro hR
      obtain ⟨i,hi⟩ := hR
      have hiS : i ∈ S := by
        simpa only [S,crossoverWishartRadiusDefectSites,Finset.mem_filter,Finset.mem_univ,true_and,
          crossoverWishartRadiusDefect] using hi
      have hS := Finset.card_pos.mpr (show S.Nonempty from ⟨_,hiS⟩)
      rw [hSplit]
      unfold f
      rw [← mul_assoc, ← ENNReal.ofReal_pow hK₀,
        ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
        ← ENNReal.ofReal_pow (Real.exp_nonneg _)]
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ((W n:ℝ)^d)^S.card*K^S.card := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hK₀ _)
          simpa only [pow_one] using pow_le_pow_right₀ hWpow (Nat.succ_le_of_lt hS)
        _ = (((W n:ℝ)^d)*K)^S.card := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hExp₁ _
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRare
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [hw.eventually_ge_atTop 1,hExp] with n hw₁ he
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' (hE n) fun R hR => (hPoint n hw₁ he R).2 hR
  · filter_upwards [hw.eventually_ge_atTop 1,hExp,hRare.eventually_lt_const (by norm_num : (0:ℝ≥0∞)<1)]
      with n hw₁ he hRare₁
    let _ := hμ n
    refine (lintegral_mono (fun R => (hPoint n hw₁ he R).1)).trans ?_
    rw [← lintegral_add_compl (g n) (hE n)]
    have hReg : (∫⁻ R in (E n)ᶜ, g n R ∂μ n) ≤ 1 := by
      have hEq : (∫⁻ R in (E n)ᶜ, g n R ∂μ n) = ∫⁻ _ in (E n)ᶜ, (1:ℝ≥0∞) ∂μ n := by
        refine setLIntegral_congr_fun (hE n).compl fun R hR => ?_
        unfold g
        apply Finset.prod_eq_one
        intro i _
        exact ite_eq_right (fun hi => hR ⟨i,hi⟩)
      rw [hEq, lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact prob_le_one
    exact (add_le_add hRare₁.le hReg).trans_eq (by norm_num)

end NHBandPoisson
