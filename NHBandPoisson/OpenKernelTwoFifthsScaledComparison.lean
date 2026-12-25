module

public import NHBandPoisson.OpenKernelTwoFifthsNormalizedLaw
public import NHBandPoisson.OpenPathCompensatedSqrtLogWidth

/-! Outside the region of exact agreement, the actual and clipped
densities are bounded by a common half-width envelope. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

def scaledOpenKernelTwoFifthsDensity {n : ℕ} (k : ℕ) (z : ℂ) (x : Fin (n + 1) → ℝ) : ℝ :=
  openKernelTwoFifthsDensity k z (fun i ↦ (Real.sqrt ((k + 2 : ℕ) : ℝ))⁻¹ * x i)

theorem scaledOpenKernelTwoFifthsDensity_pos {n : ℕ} (k : ℕ) (z : ℂ) (x : Fin (n + 1) → ℝ) :
    0 < scaledOpenKernelTwoFifthsDensity k z x := openKernelTwoFifthsDensity_pos k z _

theorem measurable_scaledOpenKernelTwoFifthsDensity {n : ℕ} (k : ℕ) {z : ℂ} (hz : ‖z‖ ^ 2 = 2 / 5) :
    Measurable (scaledOpenKernelTwoFifthsDensity (n := n) k z) :=
  (measurable_openKernelTwoFifthsDensity k hz).comp (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).const_mul _)

theorem integrable_scaledOpenKernelTwoFifthsDensity {n : ℕ} (k : ℕ) {z : ℂ} (hz : ‖z‖ ^ 2 = 2 / 5) :
    Integrable (scaledOpenKernelTwoFifthsDensity (n := n) k z) := by
  obtain ⟨hI, _⟩ := exists_openPinnedKernelIncrementLaw_eq_twoFifths (k := k) (n := n) hz
  have hS : 0 < Real.sqrt ((k + 2 : ℕ) : ℝ) := by positivity
  exact hI.comp_smul (inv_ne_zero hS.ne')

theorem openPinnedKernelIncrementLaw_map_sqrtWidth_eq_twoFifths {k n : ℕ} {z : ℂ} (hz : ‖z‖ ^ 2 = 2 / 5) :
    (openPinnedKernelIncrementLaw (k + 1) (n + 1) z).map
      (fun x i ↦ Real.sqrt ((k + 2 : ℕ) : ℝ) * x i) =
    normalizedPositiveDensityLaw volume (scaledOpenKernelTwoFifthsDensity k z)
      (measurable_scaledOpenKernelTwoFifthsDensity k hz) (integrable_scaledOpenKernelTwoFifthsDensity k hz)
      (scaledOpenKernelTwoFifthsDensity_pos k z) := by
  obtain ⟨hI, h⟩ := exists_openPinnedKernelIncrementLaw_eq_twoFifths (k := k) (n := n) hz
  let s := Real.sqrt ((k + 2 : ℕ) : ℝ)
  have hs : 0 < s := by unfold s; positivity
  rw [h]
  apply map_normalizedPositiveDensityLaw_coord_smul hs
  intro x
  unfold scaledOpenKernelTwoFifthsDensity
  congr 1
  funext i
  change x i = s⁻¹ * (s * x i)
  rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

theorem exists_scaledOpenKernelTwoFifthsDensity_sub_clipped_weighted_integral_le :
    ∃ B ≥ (0 : ℝ), ∀ (k n : ℕ) (_hk : 100 ≤ k) {z : ℂ} (_hz : ‖z‖ ^ 2 = 2 / 5),
      let W : ℝ := (k + 2 : ℕ)
      let q : ℝ := 2 / 5
      76516 ≤ (openPathCoercivityConstant q / 4) * Real.sqrt (W / 2) →
      ∀ {K : ℝ} (_hK : 0 ≤ K) (ψ : (Fin (n + 1) → ℝ) → ℝ) (_hψ : Measurable ψ)
        (_hψ₀ : ∀ x, 0 ≤ ψ x) (_hψBound : ∀ x, ψ x ≤ K * Real.exp
          ((openPathCoercivityConstant q / 16) * ∑ i, |x i|)),
      let f := scaledOpenKernelTwoFifthsDensity (n := n) k z
      let d := scaledOpenPathCompensatedDensity q q W (openKernelClippedLogPrefactor (n := n) k z)
      Integrable (fun x ↦ |f x - d x| * ψ x) ∧
      (∫ x, |f x - d x| * ψ x) / (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x) ≤
        (2 * K) * Real.exp (B * ((n + 1 : ℕ) : ℝ) - (openPathCoercivityConstant q / 4) * W) := by
  let q : ℝ := 2 / 5
  have hq : 0 ≤ q := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  let C := openPathCoercivityConstant q
  have hC := openPathCoercivityConstant_pos hq₂
  obtain ⟨B, hB, hEnv⟩ := exists_integral_openPathOuterLaplaceEnvelope_div_le hq hq₂
  refine ⟨B + Real.log 4, add_nonneg hB (Real.log_nonneg (by norm_num)), ?_⟩
  intro k n hk z hz W q' hGap K hK ψ hψ hψ₀ hψBound
  let X := Fin (n + 1) → ℝ
  let H := openKernelClippedLogPrefactor (n := n) k z
  let u := W / 2
  let s := Real.sqrt W
  let t := Real.sqrt u
  let a := t / s
  let b := a / 2
  let U := openPathIncrementCube n s
  let f := scaledOpenKernelTwoFifthsDensity (n := n) k z
  let d := scaledOpenPathCompensatedDensity q q W H
  let e := scaledOpenPathCompensatedDensity q q u H
  let E := openPathOuterLaplaceEnvelope (n := n) C t
  let Z := ∫ x : X, openPathFlatGaussianWeight q x
  have hW : 2 ≤ W := by
    unfold W
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hWp : 0 < W := by linarith only [hW]
  have hu : 1 ≤ u := by unfold u; linarith only [hW]
  have hs : 0 < s := Real.sqrt_pos.mpr hWp
  have ht : 0 < t := Real.sqrt_pos.mpr (zero_lt_one.trans_le hu)
  have ha : 0 < a := div_pos ht hs
  have hScale : a * s = t := div_mul_cancel₀ _ hs.ne'
  have ha₀ : 1 / 2 ≤ a := by
    apply (le_div_iff₀ hs).mpr
    have hh : s ≤ 2 * t := by
      apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) ht.le)
      unfold s t
      rw [mul_pow, Real.sq_sqrt hWp.le, Real.sq_sqrt (zero_le_one.trans hu)]
      unfold u
      linarith only [hW]
    linarith only [hh]
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q n)
    (integrable_openPathFlatGaussianWeight hq hq₁ n) (fun _ ↦ Real.exp_pos _)
  have hH : Measurable H := (continuous_openKernelClippedLogPrefactor hk z).measurable
  have hLip (x : X) : |H x - H 0| ≤ 76516 * ∑ i, |x i| := by
    simpa only [Pi.zero_apply, sub_zero] using abs_openKernelClippedLogPrefactor_sub_le (n := n) hk z x 0
  have hb : 0 < b := half_pos ha
  have hb₀ : 1 / 4 ≤ b := by unfold b; linarith only [ha₀]
  have hEq (x : X) (hx : x ∈ U) : f x = d x :=
    openKernelTwoFifthsDensity_eq_clipped_of_abs_le_one k z _
      (scaled_coords_abs_le_of_mem_cube hWp (R := 1) (by simpa only [mul_one] using hx) (Fin.last n))
  have hOut (x : X) (hx : x ∈ Uᶜ) : |f x - d x| ≤ 2 * E (a • x) := by
    let y (i : Fin (n + 1)) := s⁻¹ * x i
    have hy : (fun i ↦ t⁻¹ * (a • x) i) = y := by
      funext i
      change t⁻¹ * (a * x i) = s⁻¹ * x i
      unfold a
      field_simp [ht.ne', hs.ne']
    have hDef : e (a • x) = Real.exp (-u * openPathCompensatedEnergy q q y + (H y - H 0)) := by
      unfold e scaledOpenPathCompensatedDensity
      change Real.exp (-u * openPathCompensatedEnergy q q (fun i ↦ t⁻¹ * (a • x) i) +
        (H (fun i ↦ t⁻¹ * (a • x) i) - H 0)) = _
      rw [hy]
    have hF : f x ≤ e (a • x) := by
      rw [hDef]
      exact openKernelTwoFifthsDensity_le_half_energy k z y
    have hD : d x ≤ e (a • x) := by
      rw [hDef]
      apply Real.exp_le_exp.mpr
      have hN : 0 ≤ openPathCompensatedEnergy q q y :=
        (openPathCompensatedEnergy_nonneg_strict hq hq₂ hq hq₂.le y).1
      change -W * openPathCompensatedEnergy q q y + (H y - H 0) ≤
        -u * openPathCompensatedEnergy q q y + (H y - H 0)
      unfold u
      linarith only [mul_nonneg hWp.le hN]
    have hAU : a • x ∉ openPathIncrementCube n t := by
      intro hx'
      apply hx
      apply mem_openPathIncrementCube.mpr
      intro i
      have hi := mem_openPathIncrementCube.mp hx' i
      change |a * x i| ≤ t at hi
      rw [abs_mul, abs_of_pos ha, ← hScale] at hi
      exact le_of_mul_le_mul_left hi ha
    have hEnv' : e (a • x) ≤ E (a • x) :=
      scaledOpenPathCompensatedDensity_le_outerEnvelope hq hq₂ hq hq₂.le hu hGap ht.le le_rfl hLip hAU
    have hAbs : |f x - d x| ≤ f x + d x := by
      have hf : 0 < f x := openKernelTwoFifthsDensity_pos _ _ _
      have hd : 0 < d x := Real.exp_pos _
      exact (abs_sub _ _).trans_eq (by rw [abs_of_pos hf, abs_of_pos hd])
    exact hAbs.trans ((add_le_add (hF.trans hEnv') (hD.trans hEnv')).trans_eq (by ring))
  have hBound (x : X) : |f x - d x| * ψ x ≤ (2 * K) * E (b • x) := by
    by_cases hx : x ∈ U
    · rw [hEq x hx, sub_self, abs_zero, zero_mul]
      exact mul_nonneg (by positivity) (by unfold E openPathOuterLaplaceEnvelope; positivity)
    let S := ∑ i, |x i|
    let A := Real.exp (-(C / 2) * t ^ 2 + C * ((n + 1 : ℕ) : ℝ) / 8)
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hBefore : |f x - d x| * ψ x ≤ (2 * E (a • x)) * (K * Real.exp ((C / 16) * S)) :=
      mul_le_mul (hOut x hx) (hψBound x) (hψ₀ x)
        (show 0 ≤ 2 * E (a • x) by unfold E openPathOuterLaplaceEnvelope; positivity)
    refine hBefore.trans ?_
    have hER (c : ℝ) (hc : 0 ≤ c) : E (c • x) = A * Real.exp (-((C / 4) * (c * S))) := by
      change A * Real.exp (-((C / 4) * ∑ i, |c * x i|)) = A * Real.exp (-((C / 4) * (c * S)))
      simp only [abs_mul, abs_of_nonneg hc, ← Finset.mul_sum, S]
    rw [hER a ha.le, hER b hb.le]
    have hExp : -((C / 4) * (a * S)) + (C / 16) * S ≤ -((C / 4) * (b * S)) := by
      have h := mul_le_mul_of_nonneg_right ha₀ (mul_nonneg hC.le hS)
      unfold b
      linarith only [h]
    calc
      _ = (2 * K * A) * Real.exp (-((C / 4) * (a * S)) + (C / 16) * S) := by
        rw [Real.exp_add]
        ring
      _ ≤ (2 * K * A) * Real.exp (-((C / 4) * (b * S))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by unfold A; positivity)
      _ = _ := by ring
  have hEI : Integrable E := (hEnv n t).1
  have hEIx : Integrable (fun x ↦ E (b • x)) := hEI.comp_smul hb.ne'
  have hfM : Measurable f := measurable_scaledOpenKernelTwoFifthsDensity k hz
  have hdM : Measurable d := measurable_scaledOpenPathCompensatedDensity q q W hH
  have hDiff : Integrable (fun x ↦ |f x - d x| * ψ x) := by
    refine (hEIx.const_mul (2 * K)).mono'
      ((continuous_abs.measurable.comp (hfM.sub hdM)).mul hψ).aestronglyMeasurable ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hψ₀ x))]
    exact hBound x
  have hIneq : (∫ x, |f x - d x| * ψ x) ≤ (2 * K) * (∫ x, E (b • x)) := by
    rw [← integral_const_mul]
    exact integral_mono hDiff (hEIx.const_mul _) hBound
  have hPow : (b ^ (n + 1))⁻¹ ≤ Real.exp (Real.log 4 * ((n + 1 : ℕ) : ℝ)) := by
    have h : b⁻¹ ≤ 4 :=
      ((inv_le_inv₀ hb (by norm_num : (0 : ℝ) < 1 / 4)).mpr hb₀).trans_eq (by norm_num)
    calc
      _ = b⁻¹ ^ (n + 1) := (inv_pow _ _).symm
      _ ≤ (4 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (inv_nonneg.mpr hb.le) h _
      _ = _ := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  have hScaleInt : (∫ x, E (b • x)) = (b ^ (n + 1))⁻¹ * ∫ x, E x := by
    rw [Measure.integral_comp_smul_of_nonneg volume _ _ (hR := hb.le),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
  refine ⟨hDiff, ?_⟩
  change (∫ x, |f x - d x| * ψ x) / Z ≤ _
  calc
    _ ≤ ((2 * K) * (∫ x, E (b • x))) / Z := div_le_div_of_nonneg_right hIneq hZ.le
    _ = (2 * K) * (b ^ (n + 1))⁻¹ * ((∫ x, E x) / Z) := by rw [hScaleInt]; ring
    _ ≤ (2 * K) * Real.exp (Real.log 4 * ((n + 1 : ℕ) : ℝ)) *
        Real.exp (B * ((n + 1 : ℕ) : ℝ) - (C / 2) * t ^ 2) := by
      have hNN : 0 ≤ (∫ x, E x) / Z :=
        div_nonneg (integral_nonneg fun _ ↦ by unfold E openPathOuterLaplaceEnvelope; positivity) hZ.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hPow (by positivity)) (hEnv n t).2 hNN (by positivity)
    _ = _ := by
      have ht₂ : t ^ 2 = W / 2 := Real.sq_sqrt (zero_le_one.trans hu)
      rw [ht₂, mul_assoc (2 * K), ← Real.exp_add]
      congr 2
      ring

theorem exists_scaledOpenKernelTwoFifthsDensity_sub_clipped_integral_le :
    ∃ B ≥ (0 : ℝ), ∀ (k n : ℕ) (_hk : 100 ≤ k) {z : ℂ} (_hz : ‖z‖ ^ 2 = 2 / 5),
      let W : ℝ := (k + 2 : ℕ)
      let q : ℝ := 2 / 5
      76516 ≤ (openPathCoercivityConstant q / 4) * Real.sqrt (W / 2) →
      (∫ x : Fin (n + 1) → ℝ, |scaledOpenKernelTwoFifthsDensity k z x -
        scaledOpenPathCompensatedDensity q q W (openKernelClippedLogPrefactor k z) x|) /
        (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x) ≤
        2 * Real.exp (B * ((n + 1 : ℕ) : ℝ) - (openPathCoercivityConstant q / 4) * W) := by
  obtain ⟨B, hB, h⟩ := exists_scaledOpenKernelTwoFifthsDensity_sub_clipped_weighted_integral_le
  refine ⟨B, hB, ?_⟩
  intro k n hk z hz W q hGap
  have hK : (0 : ℝ) ≤ 1 := zero_le_one
  have hQ : 0 < openPathCoercivityConstant q :=
    openPathCoercivityConstant_pos (by norm_num [q])
  have h' := h k n hk hz hGap hK (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one)
    (fun x ↦ by
      rw [one_mul]
      exact Real.one_le_exp (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
  simpa only [mul_one] using h'.2

end NHBandPoisson
