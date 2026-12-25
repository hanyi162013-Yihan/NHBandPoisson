module

public import NHBandPoisson.CrossoverSpatialOrdinaryFullMass

/-! After a positive failure has selected the exceptional integral,
the entire radial and angular measure costs a fixed polynomial
in the width. No radial or angular rarity is required. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped BigOperators ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))

set_option maxHeartbeats 4200000 in
theorem exists_crossoverSpatialMixedFullWeightedMass_le_widthPow (k p : ℕ) {r : ℝ} (hr : 0 < r) :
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
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n in atTop,
        crossoverSpatialMixedFullWeightedMass k (l n) (W n) p (Δ n)
          r (B*(1+(l n+1:ℝ))^2) (t n) c q G (g n) ≤
          C*ENNReal.ofReal ((W n:ℝ)^Fintype.card K[k]) := by
  let d := Fintype.card K[k]
  obtain ⟨α,hα,HR⟩ := exists_crossoverSpatialRadialWeightedDefect (k+1) p d (Nat.succ_pos k) hr
  refine ⟨α,hα,?_⟩
  intro c G H B qMax hc hG hH hB hMax
  obtain ⟨q,A,B₀,hq,hqMax,hA,hB₀,HA⟩ := exists_crossoverSpatialAngularFullEnvelope_conditional_le
    k hc hG (show 0 < 2*H by positivity) hMax
  refine ⟨q,hq,hqMax,?_⟩
  intro l W hW hL hAspect Δ hΔ t ht μ g hg G₀ hG₀ hGsq
  let w (n : ℕ) := W n-(k+1)
  let S := (2:ℝ≥0∞)^(1/2:ℝ)*G₀^(1/2:ℝ)
  let C := ENNReal.ofReal A*S
  have hS : S ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hG₀)
  refine ⟨C,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS,?_⟩
  have hw : Tendsto w atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [hW.eventually_ge_atTop (m+(k+1))] with n hn
    unfold w
    omega
  have hAspect' : ∀ᶠ n in atTop, (l n+1:ℝ) ≤ (2*H)*(w n:ℝ) := by
    filter_upwards [hAspect,hW.eventually_ge_atTop (2*(k+1))] with n hAn hwₙ
    have hHalf : (W n:ℝ) ≤ 2*(w n:ℝ) := by
      have hsub : k+1 ≤ W n := by omega
      have hw₂ : (2:ℝ)*(k+1:ℝ) ≤ W n := by exact_mod_cast hwₙ
      unfold w
      rw [Nat.cast_sub hsub]
      push_cast
      linarith
    exact hAn.trans ((mul_le_mul_of_nonneg_left hHalf hH.le).trans_eq (by ring))
  have hRad := (HR hB hH.le hB₀ l W hW hAspect Δ hΔ t ht g hg hG₀ hGsq).2
  filter_upwards [HA l w hw hL hAspect',hRad] with n hAng hRadn
  let η := Measure.pi (fun _ : J[l n] => complexUnitaryHaar (Fin (k+1)))
  let Z := crossoverCompactAngularTangentVolume k (l n) (w n)
  let f (R : J[l n] → M[k]) := (∏ i, crossoverWishartRadiusDefectWeightWithPenalty r
    (B*(1+(l n+1:ℝ))^2) (t n) p (R i))*g n R
  let I (R : J[l n] → M[k]) := (∫⁻ Y : J[l n] → U[k], crossoverSpatialAngularFullEnvelope
    (crossoverWishartRadiusDefectSites r R) (w n) c q G Y ∂η) / Z
  let Q := ENNReal.ofReal A*ENNReal.ofReal ((W n:ℝ)^d)
  let F (R : J[l n] → M[k]) :=
    (ENNReal.ofReal B₀)^(crossoverWishartRadiusDefectSites r R).card * f R
  have hDom (R : J[l n] → M[k]) : f R*I R ≤ Q*F R := by
    have h := hAng (crossoverWishartRadiusDefectSites r R)
    have hp : (w n:ℝ)^d ≤ (W n:ℝ)^d :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.sub_le (W n) (k+1))) _
    refine (mul_le_mul' le_rfl (h.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hp)))).trans_eq ?_
    unfold Q F
    ac_rfl
  change (∫⁻ R, f R*I R ∂μ n) ≤ _
  refine (lintegral_mono hDom).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  have hF : (∫⁻ R, F R ∂μ n) ≤ S := by simpa only [F,f,μ,S,mul_assoc] using hRadn
  refine (mul_le_mul' le_rfl hF).trans_eq ?_
  unfold C
  ac_rfl

end NHBandPoisson
