module

public import NHBandPoisson.CrossoverSpatialAngularDefectConditional
public import NHBandPoisson.CrossoverSpatialRadialWeightedDefect

/-! The shifted radial law and the compact angular localization
jointly suppress every nonempty radial or angular defect sector. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped BigOperators ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

noncomputable def crossoverSpatialMixedDefectMass (k l W p : ℕ) (Δ : M[k])
    (r H t c q G : ℝ) : ℝ≥0∞ :=
  let w := W-(k+1)
  let ν := (ginibreScaledWishartLaw (W:ℝ) W (k+1)).map (fun R => R-Δ)
  let μ := Measure.pi (fun _ : J[l] => ν)
  let η := Measure.pi (fun _ : J[l] => complexUnitaryHaar (Fin (k+1)))
  ∫⁻ R : J[l] → M[k],
    (∏ i, crossoverWishartRadiusDefectWeightWithPenalty r H t p (R i)) *
      ((∫⁻ Y : J[l] → U[k], crossoverSpatialAngularDefectEnvelope
        (crossoverWishartRadiusDefectSites r R) w c q G Y ∂η) /
        crossoverCompactAngularTangentVolume k l w) ∂μ

noncomputable def crossoverSpatialMixedDefectWeightedMass (k l W p : ℕ) (Δ : M[k])
    (r H t c q G : ℝ) (g : (J[l] → M[k]) → ℝ≥0∞) : ℝ≥0∞ :=
  let w := W-(k+1)
  let ν := (ginibreScaledWishartLaw (W:ℝ) W (k+1)).map (fun R => R-Δ)
  let μ := Measure.pi (fun _ : J[l] => ν)
  let η := Measure.pi (fun _ : J[l] => complexUnitaryHaar (Fin (k+1)))
  ∫⁻ R : J[l] → M[k],
    ((∏ i, crossoverWishartRadiusDefectWeightWithPenalty r H t p (R i)) * g R) *
      ((∫⁻ Y : J[l] → U[k], crossoverSpatialAngularDefectEnvelope
        (crossoverWishartRadiusDefectSites r R) w c q G Y ∂η) /
        crossoverCompactAngularTangentVolume k l w) ∂μ

set_option maxHeartbeats 10500000 in
theorem exists_tendsto_crossoverSpatialMixedDefectWeightedMass (k p : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ α > 0, ∀ {c G H B qMax : ℝ}, 0 < c → 0 ≤ G → 0 < H → 0 ≤ B → 0 < qMax →
      ∃ q > 0, q ≤ qMax ∧
      ∀ (l W : ℕ → ℕ), Tendsto W atTop atTop →
      (∀ᶠ n in atTop, 3 ≤ l n+1) → (∀ᶠ n in atTop, (l n+1:ℝ) ≤ H*W n) →
      ∀ (Δ : ℕ → M[k]), Tendsto Δ atTop (𝓝 0) →
      ∀ (t : ℕ → ℝ), (∀ᶠ n in atTop, t n ≤ α*W n) →
      let μ n := Measure.pi (fun _ : J[l n] =>
        (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)).map (fun R => R-Δ n))
      ∀ (g : (n : ℕ) → (J[l n] → M[k]) → ℝ≥0∞), (∀ n, Measurable (g n)) →
      ∀ {G₀ : ℝ≥0∞}, G₀ ≠ ⊤ → (∀ᶠ n in atTop, (∫⁻ R, g n R^2 ∂μ n) ≤ G₀) →
      Tendsto (fun n => crossoverSpatialMixedDefectWeightedMass k (l n) (W n) p (Δ n)
        r (B*(1+(l n+1:ℝ))^2) (t n) c q G (g n)) atTop (𝓝 0) := by
  let d := Fintype.card K[k]
  obtain ⟨α,hα,hRad⟩ := exists_crossoverSpatialRadialWeightedDefect (k+1) p d (Nat.succ_pos k) hr
  refine ⟨α,hα,?_⟩
  intro c G H B qMax hc hG hH hB hqMax
  obtain ⟨q₀,A,C,β,W₀,hq₀,hA,hC,hβ,hW₀,hAng⟩ :=
    exists_crossoverSpatialAngularDefectEnvelope_conditional_le k hc hG (show 0 < 2*H by positivity)
  let q := min qMax q₀
  have hq : 0 < q := lt_min hqMax hq₀
  refine ⟨q,hq,min_le_left _ _,?_⟩
  intro l W hW hL hAspect Δ hΔ t ht μ g hg G₀ hG₀ hGsq
  let w (n : ℕ) := W n-(k+1)
  let L (n : ℕ) := l n+1
  let j (n : ℕ) : ℝ := w n
  let h (n : ℕ) := B*(1+(l n+1:ℝ))^2
  let η n := Measure.pi (fun _ : J[l n] => complexUnitaryHaar (Fin (k+1)))
  let E (n : ℕ) : Set (J[l n] → M[k]) := crossoverWishartRadiusBadSet r
  let f (n : ℕ) (R : J[l n] → M[k]) :=
    (ENNReal.ofReal C)^(crossoverWishartRadiusDefectSites r R).card *
      ((∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (h n) (t n) p (R i))*g n R)
  let Z n := crossoverCompactAngularTangentVolume k (l n) (w n)
  let V n := ENNReal.ofReal ((W n:ℝ)^d)
  let Co := ENNReal.ofReal (A*C)
  let K := (2:ℝ≥0∞)^(1/2:ℝ)*G₀^(1/2:ℝ)
  have hK : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hG₀)
  let aDecay := β*q
  let X n := ENNReal.ofReal ((j n)^d * crossoverDefectSetSum (l n+1)
    (C*Real.exp (-β*(j n)*q)))
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hDecay : 0 < aDecay := mul_pos hβ hq
  have hw : Tendsto w atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [hW.eventually_ge_atTop (m+(k+1))] with n hn
    unfold w
    omega
  have hj : Tendsto j atTop atTop := tendsto_natCast_atTop_atTop.comp hw
  have hAspect' : ∀ᶠ n in atTop, (l n+1:ℝ) ≤ (2*H)*j n := by
    filter_upwards [hAspect,hW.eventually_ge_atTop (2*(k+1))] with n hAn hwₙ
    have hHalf : (W n:ℝ) ≤ 2*j n := by
      have hsub : k+1 ≤ W n := by omega
      have hw₂ : (2:ℝ)*(k+1:ℝ) ≤ W n := by exact_mod_cast hwₙ
      dsimp only [j, w]
      rw [Nat.cast_sub hsub]
      push_cast
      linarith
    exact hAn.trans ((mul_le_mul_of_nonneg_left hHalf hH.le).trans_eq (by ring))
  have hR : (Tendsto (fun n => V n*(∫⁻ R in E n, f n R ∂μ n)) atTop (𝓝 0)) ∧
      (∀ᶠ n in atTop, (∫⁻ R, f n R ∂μ n) ≤ K) := by
    simpa only [f,E,h,V,K,mul_assoc] using
      hRad hB hH.le hC l W hW hAspect Δ hΔ t ht g hg hG₀ hGsq
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_crossoverWishartRadiusBadSet_fin r
  have hf (n : ℕ) : Measurable (f n) := by
    have hExp : Real.exp (Real.log C) = C := Real.exp_log (zero_lt_one.trans_le hC)
    have he (R : J[l n] → M[k]) :
        f n R = (∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (h n)
          (t n+Real.log C) p (R i))*g n R := by
      rw [prod_crossoverWishartRadiusDefectWeightWithPenalty_add R r (h n) (t n) (Real.log C)
        (by unfold h; positivity), hExp]
      simp only [f,mul_assoc]
    rw [show f n = fun R => (∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (h n)
      (t n+Real.log C) p (R i))*g n R from funext he]
    exact (Finset.measurable_fun_prod _ fun i _ =>
      (measurable_crossoverWishartRadiusDefectWeightWithPenalty _ _ _ _).comp (measurable_pi_apply i)).mul (hg n)
  have hX : Tendsto X atTop (𝓝 0) := by
    let F n := (j n)^d * crossoverDefectSetSum (L n) ((C*j n)*Real.exp (-aDecay*j n))
    have hAspect'' : ∀ᶠ n in atTop, (L n:ℝ) ≤ (2*H)*j n := by
      simpa only [L,Nat.cast_add,Nat.cast_one] using hAspect'
    have hF : Tendsto F atTop (𝓝 0) := by
      simpa only [F,pow_one,zero_mul,Real.exp_zero,mul_one] using
        tendsto_crossoverDefectSetSum_weighted j L hj (by positivity : 0 ≤ 2*H) (B := 0) (D := C)
          (by norm_num) hC₀ hDecay hAspect'' d 1
    have hUp := (ENNReal.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.comp hF
    rw [ENNReal.ofReal_zero] at hUp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [hj.eventually_ge_atTop 1] with n hn
    apply ENNReal.ofReal_le_ofReal
    have hExp : -β*(j n)*q = -aDecay*j n := by unfold aDecay; ring
    have hBase : C*Real.exp (-β*(j n)*q) ≤ (C*j n)*Real.exp (-aDecay*j n) := by
      rw [hExp]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₀ hn) (Real.exp_nonneg _)
    unfold F
    apply mul_le_mul_of_nonneg_left _ (by unfold j; positivity)
    exact Finset.sum_le_sum fun S _ => pow_le_pow_left₀ (by positivity) hBase S.card
  have hUpper : Tendsto (fun n => Co*(V n*(∫⁻ R in E n, f n R ∂μ n) + X n*K)) atTop (𝓝 0) := by
    have hX' : Tendsto (fun n => X n*K) atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const (b := K) hX (Or.inr hK)
    have hSum := hR.1.add hX'
    have hSum' := ENNReal.Tendsto.const_mul (a := Co) hSum (Or.inr ENNReal.ofReal_ne_top)
    simpa only [add_zero, mul_zero] using hSum' 
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hL,hj.eventually_ge_atTop W₀,hAspect',hR.2] with n hn hw₀ hAn hRad₂
  let a (R : J[l n] → M[k]) := (∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (h n) (t n) p (R i))*g n R
  let I (R : J[l n] → M[k]) :=
    (∫⁻ Y : J[l n] → U[k], crossoverSpatialAngularDefectEnvelope
      (crossoverWishartRadiusDefectSites r R) (w n) c q G Y ∂η n) / Z n
  have hWle : (j n) ≤ W n := by
    unfold j w
    exact_mod_cast Nat.sub_le (W n) (k+1)
  have hV : ENNReal.ofReal ((j n)^d) ≤ V n :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by unfold j; positivity) hWle _)
  have hPoint (R : J[l n] → M[k]) :
      a R*I R ≤ Co*(V n*(E n).indicator (f n) R + X n*f n R) := by
    let S := crossoverWishartRadiusDefectSites r R
    have hb := hAng (l n) (w n) hn hw₀ hAn q hq.le (min_le_right _ _) S
    change I R ≤ Co*(ENNReal.ofReal C)^S.card *
      ((if S.Nonempty then ENNReal.ofReal ((j n)^d) else 0)+X n) at hb
    have hRp : S.Nonempty ↔ R ∈ E n := (mem_crossoverWishartRadiusBadSet_iff_nonempty r R).symm
    refine (mul_le_mul' le_rfl hb).trans ?_
    change _ ≤ Co*(V n*(E n).indicator (fun R => f n R) R + X n*((ENNReal.ofReal C)^S.card*a R))
    by_cases hS : S.Nonempty
    · rw [ite_eq_left hS, indicator_of_mem (hRp.mp hS)]
      change _ ≤ Co*(V n*((ENNReal.ofReal C)^S.card*a R) + X n*((ENNReal.ofReal C)^S.card*a R))
      rw [← add_mul]
      exact (show _ = Co*((ENNReal.ofReal ((j n)^d)+X n)*((ENNReal.ofReal C)^S.card*a R)) by ac_rfl).le.trans
        (mul_le_mul' le_rfl (mul_le_mul' (add_le_add hV le_rfl) le_rfl))
    · rw [ite_eq_right hS, indicator_of_notMem (fun h => hS (hRp.mpr h)), mul_zero, zero_add, zero_add]
      exact le_of_eq (by ac_rfl)
  change ∫⁻ R, a R*I R ∂μ n ≤ _
  refine (lintegral_mono hPoint).trans ?_
  have hCo : Co ≠ ⊤ := ENNReal.ofReal_ne_top
  have hV₁ : V n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hX₁ : X n ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hCo,
    lintegral_add_left (show Measurable (fun R => V n*(E n).indicator (f n) R) from
      ((hf n).indicator (hE n)).const_mul _),
    lintegral_const_mul' _ _ hV₁, lintegral_const_mul' _ _ hX₁,
    lintegral_indicator (hE n)]
  exact mul_le_mul' le_rfl (add_le_add_right (mul_le_mul' le_rfl hRad₂) _)

set_option maxHeartbeats 10500000 in
theorem exists_tendsto_crossoverSpatialMixedDefectMass (k p : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ α > 0, ∀ {c G H B qMax : ℝ}, 0 < c → 0 ≤ G → 0 < H → 0 ≤ B → 0 < qMax →
      ∃ q > 0, q ≤ qMax ∧
      ∀ (l W : ℕ → ℕ), Tendsto W atTop atTop →
      (∀ᶠ n in atTop, 3 ≤ l n+1) → (∀ᶠ n in atTop, (l n+1:ℝ) ≤ H*W n) →
      ∀ (Δ : ℕ → M[k]), Tendsto Δ atTop (𝓝 0) →
      ∀ (t : ℕ → ℝ), (∀ᶠ n in atTop, t n ≤ α*W n) →
      Tendsto (fun n => crossoverSpatialMixedDefectMass k (l n) (W n) p (Δ n)
        r (B*(1+(l n+1:ℝ))^2) (t n) c q G) atTop (𝓝 0) := by
  obtain ⟨α,hα,H⟩ := exists_tendsto_crossoverSpatialMixedDefectWeightedMass k p hr
  refine ⟨α,hα,?_⟩
  intro c G H₀ B qMax hc hG hH hB hqMax
  obtain ⟨q,hq,hqMax',HW⟩ := H hc hG hH hB hqMax
  refine ⟨q,hq,hqMax',?_⟩
  intro l W hW hL hAspect Δ hΔ t ht
  have hMom : ∀ᶠ n in atTop,
      (∫⁻ _ : J[l n] → M[k], (1:ℝ≥0∞)^2 ∂Measure.pi (fun _ : J[l n] =>
        (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)).map (fun R => R-Δ n))) ≤ 1 := by
    apply Eventually.of_forall
    intro n
    let ν := (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)).map (fun R => R-Δ n)
    let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
      isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) (W n)
    let _ : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff (continuous_id.sub continuous_const).measurable.aemeasurable).mpr
        inferInstance
    change (∫⁻ _ : J[l n] → M[k], (1:ℝ≥0∞)^2 ∂Measure.pi (fun _ => ν)) ≤ 1
    simp
  simpa only [crossoverSpatialMixedDefectWeightedMass,crossoverSpatialMixedDefectMass,mul_one] using
    HW l W hW hL hAspect Δ hΔ t ht (fun _ _ => 1) (fun _ => measurable_const) ENNReal.one_ne_top hMom

end NHBandPoisson
