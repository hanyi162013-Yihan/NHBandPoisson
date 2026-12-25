module

public import NHBandPoisson.OpenPathClippedSignedLogError
public import NHBandPoisson.CenteredExponentialWeight

/-! Centering the signed log error bounds the central change of density.
The cubic envelope separately controls the scalar needed for centering. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson

def openPathSignedErrorCenter {n : ℕ} (q r W T : ℝ)
    (H : (Fin (n + 1) → ℝ) → ℝ) : ℝ :=
  ∫ x, openPathClippedSignedLogError q r W T H x
    ∂((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp))

theorem exists_openPathCenteredSignedComparison_mul {q : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ A C K : ℝ, 0 < K ∧ 0 < A ∧ 0 < C ∧ ∀ (n : ℕ) {r W T L : ℝ},
      r ∈ Icc 0 1 → 0 < W → 0 ≤ T → T / Real.sqrt W ≤ 1 → 0 ≤ L →
      ∀ {H : (Fin (n + 1) → ℝ) → ℝ}, Measurable H →
      (∀ x y, |H x - H y| ≤ L * ∑ i, |x i - y i|) →
      let s := Real.sqrt W
      let M : ℝ := (n + 1 : ℕ)
      let D := 2 * Real.exp (1 / (2 * (2 * (1 - q) / 9)))
      let f := scaledOpenPathCompensatedDensity q r W H
      let g := openPathFlatGaussianWeight (n := n) q
      let U := openPathIncrementCube n T
      let c := Real.exp (-openPathSignedErrorCenter q r W T H)
      let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
      (∀ ψ : (Fin (n + 1) → ℝ) → ℝ, Measurable ψ → (∀ x, 0 ≤ ψ x) →
        Integrable (fun x ↦ ψ x ^ 2) μ →
        (∫ x in U, |c * f x - g x| * ψ x) / (∫ x, g x) ≤
          Real.sqrt (Real.exp (4 * M * (((C * T ^ 2 + L) / s) * K) ^ 2) - 1) *
            Real.sqrt (∫ x, ψ x ^ 2 ∂μ)) ∧
        c ≤ Real.exp ((M / s) * D * (6 * A + L) + M * (((3 * A * T ^ 2 + L) / s) * K) ^ 2) := by
  obtain ⟨A, hA, hA'⟩ := exists_openPathCompensatedEnergy_cubic_error_sumCubes
  obtain ⟨C, hC, hC'⟩ := exists_abs_openPathClippedSignedLogError_sub_le
  obtain ⟨K, hK, hK'⟩ := exists_integral_exp_centered_openPathFlat_lipschitz_le hq hq'
  obtain ⟨J, hJ, hJ'⟩ := exists_integral_exp_openPathClippedCubicEnvelope_le hq hq'
  let K' := max K J
  have hK'p : 0 < K' := hK.trans_le (le_max_left _ _)
  refine ⟨A, C, K', hK'p, hA, hC, ?_⟩
  intro n r W T L hr hW hT hT' hL H hH hLip s M D f g U c Q
  let X := Fin (n + 1) → ℝ
  let F := openPathClippedSignedLogError q r W T H
  let m := openPathSignedErrorCenter q r W T H
  let V := openPathClippedCubicEnvelope (n := n) A L s T
  let Z := ∫ x, g x
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  have hg : Integrable g := integrable_openPathFlatGaussianWeight hq₀ hq₁ n
  have hgM : Measurable g := measurable_openPathFlatGaussianWeight q n
  have hgP (x : X) : 0 < g x := Real.exp_pos _
  have hQ : Q = (normalizedPositiveDensityLaw volume g hgM hg hgP : Measure X) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq₀ hq₁ n hg
  let _ : IsProbabilityMeasure Q := hQ ▸ inferInstance
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume hgM hg hgP
  have hqB : q ∈ Icc (0 : ℝ) 1 := ⟨hq₀, hq₁.le⟩
  have hF : Measurable F := measurable_openPathClippedSignedLogError q r W T hH
  have hFV (x : X) : |F x| ≤ V x := by
    apply abs_openPathClippedSignedLogError_le_clippedCubicEnvelope hW hT
    · intro y
      simpa only [sub_zero, Pi.zero_apply] using hLip y 0
    · exact hA' q r (T / s) hqB hr (div_nonneg hT hs.le) hT'
  have hFB (x : X) : |F x| ≤ M * ((A / s) * T ^ 3 + (L / s) * T) :=
    (hFV x).trans (openPathClippedCubicEnvelope_le hA.le hL hs hT x)
  have hFL := hC' hqB hr hW hT hT' hL hLip
  have hK₁ : ((C * T ^ 2 + L) / s) * K ≤ ((C * T ^ 2 + L) / s) * K' :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hK₂ : ((3 * A * T ^ 2 + L) / s) * J ≤ ((3 * A * T ^ 2 + L) / s) * K' :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hCexp :
      (∫ x, Real.exp (2 * (F x - m)) ∂Q) ≤ Real.exp (4 * M * (((C * T ^ 2 + L) / s) * K') ^ 2) := by
    have h := hK' n (by positivity : 0 ≤ (C * T ^ 2 + L) / s) hF hFB hFL 2
    refine h.trans (Real.exp_le_exp.mpr ?_)
    rw [show M * (2 : ℝ) ^ 2 = 4 * M by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK₁ 2) (by positivity)
  have hJexp :
      (∫ x, Real.exp (V x) ∂Q) ≤ Real.exp ((M / s) * D * (6 * A + L) +
        M * (((3 * A * T ^ 2 + L) / s) * K') ^ 2) :=
    (hJ' n hA.le hL hs hT).trans (Real.exp_le_exp.mpr (add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK₂ 2) (Nat.cast_nonneg _)) _))
  refine ⟨?_, ?_⟩
  · intro ψ hψ hψ₀ hψ₂
    let e (x : X) := |Real.exp (F x - m) - 1|
    have hCentral := integral_abs_exp_centered_sub_one_mul_le Q hF hFB hCexp hψ hψ₀ hψ₂
    have hEP : Integrable (fun x ↦ e x * ψ x) Q := hCentral.1
    have hG := integrable_mul_normalizedPositiveDensityLaw volume hgM hg hgP (hQ ▸ hEP)
    rw [← hQ] at hG
    have hPoint (x : X) (hx : x ∈ U) : |c * f x - g x| = g x * e x := by
      have he := scaledOpenPathCompensatedDensity_eq_exp_signedLogError_mul_gaussian (q := q) (r := r) (H := H) hW hx
      change f x = Real.exp (F x) * g x at he
      rw [he]
      change |Real.exp (-m) * (Real.exp (F x) * g x) - g x| = _
      rw [← mul_assoc, ← Real.exp_add]
      have hEq : Real.exp (-m + F x) * g x - g x = g x * (Real.exp (F x - m) - 1) := by
        rw [neg_add_eq_sub]
        ring
      rw [hEq, abs_mul, abs_of_pos (hgP x)]
    have hWeighted (x : X) (hx : x ∈ U) : |c * f x - g x| * ψ x = g x * (e x * ψ x) := by
      rw [hPoint x hx, mul_assoc]
    have hLe : (∫ x in U, |c * f x - g x| * ψ x) ≤ ∫ x, g x * (e x * ψ x) :=
      (setIntegral_congr_fun (measurableSet_openPathIncrementCube _ _) hWeighted).le.trans
        (setIntegral_le_integral hG.1 (ae_of_all _ fun x ↦
          mul_nonneg (hgP x).le (mul_nonneg (abs_nonneg _) (hψ₀ x))))
    apply (div_le_iff₀ hZ).mpr
    rw [hG.2] at hLe
    exact hLe.trans ((mul_le_mul_of_nonneg_left hCentral.2 hZ.le).trans_eq (mul_comm _ _))
  · have hLower := one_le_integral_exp_centered_of_bounded Q hF.neg (fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hFB x)
    change 1 ≤ ∫ x, Real.exp (-F x - (∫ y, -F y ∂Q)) ∂Q at hLower
    rw [integral_neg] at hLower
    change 1 ≤ ∫ x, Real.exp (-F x - (-m)) ∂Q at hLower
    simp_rw [sub_neg_eq_add, add_comm (-F _) m, Real.exp_add] at hLower
    rw [integral_const_mul] at hLower
    have hMul := mul_le_mul_of_nonneg_left hLower (Real.exp_pos (-m)).le
    rw [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hMul
    have hE : Integrable (fun x ↦ Real.exp (-F x)) Q :=
      integrable_exp_of_measurable_abs_le hF.neg (fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hFB x)
    have hV : Measurable V := measurable_openPathClippedCubicEnvelope _ _ _ _ _
    have hVI : Integrable (fun x ↦ Real.exp (V x)) Q := integrable_exp_of_measurable_abs_le hV (fun x ↦ by
      rw [abs_of_nonneg (openPathClippedCubicEnvelope_nonneg hA.le hL hs hT x)]
      exact openPathClippedCubicEnvelope_le hA.le hL hs hT x)
    exact hMul.trans ((integral_mono hE hVI (fun x ↦ Real.exp_le_exp.mpr ((neg_le_abs _).trans (hFV x)))).trans hJexp)

theorem exists_openPathCenteredSignedComparison {q : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ A C K : ℝ, 0 < K ∧ 0 < A ∧ 0 < C ∧ ∀ (n : ℕ) {r W T L : ℝ},
      r ∈ Icc 0 1 → 0 < W → 0 ≤ T → T / Real.sqrt W ≤ 1 → 0 ≤ L →
      ∀ {H : (Fin (n + 1) → ℝ) → ℝ}, Measurable H →
      (∀ x y, |H x - H y| ≤ L * ∑ i, |x i - y i|) →
      let s := Real.sqrt W
      let M : ℝ := (n + 1 : ℕ)
      let D := 2 * Real.exp (1 / (2 * (2 * (1 - q) / 9)))
      let f := scaledOpenPathCompensatedDensity q r W H
      let g := openPathFlatGaussianWeight (n := n) q
      let U := openPathIncrementCube n T
      let c := Real.exp (-openPathSignedErrorCenter q r W T H)
      ((∫ x in U, |c * f x - g x|) / (∫ x, g x) ≤
        Real.sqrt (Real.exp (4 * M * (((C * T ^ 2 + L) / s) * K) ^ 2) - 1)) ∧
        c ≤ Real.exp ((M / s) * D * (6 * A + L) + M * (((3 * A * T ^ 2 + L) / s) * K) ^ 2) := by
  obtain ⟨A, C, K, hK, hA, hC, h⟩ := exists_openPathCenteredSignedComparison_mul hq hq'
  refine ⟨A, C, K, hK, hA, hC, ?_⟩
  intro n r W T L hr hW hT hT' hL H hH hLip s M D f g U c
  let X := Fin (n + 1) → ℝ
  let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
  let μ₀ := openPathFlatQuadraticIncrementLaw q 1 n
  let _ : IsProbabilityMeasure μ₀ := by unfold μ₀ openPathFlatQuadraticIncrementLaw; infer_instance
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (MeasurableEquiv.toLp 2 X).symm.measurable.aemeasurable).mpr inferInstance
  obtain ⟨hU, hC⟩ := h n hr hW hT hT' hL hH hLip
  refine ⟨?_, hC⟩
  have hI : Integrable (fun _ : X ↦ (1 : ℝ) ^ 2) μ := by simpa only [one_pow] using integrable_const (1 : ℝ)
  have h' := hU (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) hI
  change (∫ x in U, |c * f x - g x| * 1) / (∫ x, g x) ≤ _ *
    Real.sqrt (∫ _ : X, (1 : ℝ) ^ 2 ∂μ) at h'
  have hOne : (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  simpa only [mul_one, one_pow, hOne, Real.sqrt_one] using h'

end NHBandPoisson
