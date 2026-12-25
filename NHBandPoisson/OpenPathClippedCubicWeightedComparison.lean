module

public import NHBandPoisson.OpenPathClippedCubicComparison
public import Mathlib.MeasureTheory.Function.L2Space

/-! The cubic envelope controls central errors tested against observables
with bounded Gaussian second moment. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

theorem exists_setIntegral_abs_scaledOpenPathCompensatedDensity_sub_gaussian_cube_mul_le
    {q : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ K > (0 : ℝ), ∀ (n : ℕ) {r W L A T : ℝ}, 0 < W → 0 ≤ L → 0 ≤ A → 0 ≤ T →
      ∀ {H ψ : (Fin (n + 1) → ℝ) → ℝ},
      (∀ y, |H y - H 0| ≤ L * ∑ i, |y i|) →
      (∀ y : Fin (n + 1) → ℝ, (∀ i, |y i| ≤ T / Real.sqrt W) →
        |openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2| ≤
          A * ∑ i, |y i| ^ 3) →
      Measurable ψ → (∀ x, 0 ≤ ψ x) →
      Integrable (fun x ↦ scaledOpenPathCompensatedDensity q r W H x * ψ x) →
      Integrable (fun x ↦ openPathFlatGaussianWeight q x * ψ x) →
      Integrable (fun x ↦ ψ x ^ 2) ((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)) →
      let s := Real.sqrt W
      let M : ℝ := (n + 1 : ℕ)
      let D := 2 * Real.exp (1 / (2 * (2 * (1 - q) / 9)))
      let U := openPathIncrementCube n T
      let Z := ∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x
      (∫ x in U, |scaledOpenPathCompensatedDensity q r W H x - openPathFlatGaussianWeight q x| * ψ x) / Z ≤
        Real.sqrt (Real.exp ((M / s) * D * (6 * (2 * A) + 2 * L) +
          M * (((3 * (2 * A) * T ^ 2 + 2 * L) / s) * K) ^ 2) - 1) *
          Real.sqrt (∫ x, ψ x ^ 2 ∂((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp))) := by
  obtain ⟨K, hK, hBound⟩ := exists_integral_exp_openPathClippedCubicEnvelope_le hq hq'
  refine ⟨K, hK, ?_⟩
  intro n r W L A T hW hL hA hT H ψ hLip hCubic hψm hψ₀ hfψ hgψ hψ₂ s M D U Z
  let X := Fin (n + 1) → ℝ
  let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
  let f := scaledOpenPathCompensatedDensity q r W H
  let g := openPathFlatGaussianWeight (n := n) q
  let V := openPathClippedCubicEnvelope (n := n) A L s T
  let J (x : X) := Real.exp (V x) - 1
  let V₂ := openPathClippedCubicEnvelope (n := n) (2 * A) (2 * L) s T
  let B := M * (((2 * A) / s) * T ^ 3 + ((2 * L) / s) * T)
  let E := (M / s) * D * (6 * (2 * A) + 2 * L) + M * (((3 * (2 * A) * T ^ 2 + 2 * L) / s) * K) ^ 2
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  have hg : Integrable g := integrable_openPathFlatGaussianWeight hq₀ hq₁ n
  have hgM : Measurable g := measurable_openPathFlatGaussianWeight q n
  have hg₀ (x : X) : 0 < g x := Real.exp_pos _
  have hQ : μ = (normalizedPositiveDensityLaw volume g hgM hg hg₀ : Measure X) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq₀ hq₁ n hg
  let _ : IsProbabilityMeasure μ := hQ ▸ inferInstance
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume hgM hg hg₀
  have hV : Measurable V := measurable_openPathClippedCubicEnvelope _ _ _ _ _
  have hJ : Measurable J := hV.exp.sub_const 1
  have hV₀ (x : X) : 0 ≤ V x := openPathClippedCubicEnvelope_nonneg hA hL hs hT x
  have hJ₀ (x : X) : 0 ≤ J x := sub_nonneg.mpr (Real.one_le_exp (hV₀ x))
  have hV₂m : Measurable V₂ := measurable_openPathClippedCubicEnvelope _ _ _ _ _
  have hV₂ (x : X) : V₂ x = 2 * V x := by
    unfold V₂ V openPathClippedCubicEnvelope
    ring
  have hB (x : X) : |V₂ x| ≤ B :=
    (abs_of_nonneg (openPathClippedCubicEnvelope_nonneg (by positivity) (by positivity) hs hT x)).trans_le
      (openPathClippedCubicEnvelope_le (by positivity) (by positivity) hs hT x)
  have hE₂ : Integrable (fun x ↦ Real.exp (V₂ x)) μ := integrable_exp_of_measurable_abs_le hV₂m hB
  have hJ₂_le (x : X) : J x ^ 2 ≤ Real.exp (V₂ x) - 1 := by
    rw [hV₂, two_mul, Real.exp_add]
    unfold J
    nlinarith only [Real.one_le_exp (hV₀ x)]
  have hJ₂ : Integrable (fun x ↦ J x ^ 2) μ :=
    (hE₂.sub (integrable_const _)).mono' (hJ.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_of_nonneg (sq_nonneg (J x)), Pi.sub_apply] using hJ₂_le x)
  have hJ₂int : (∫ x, J x ^ 2 ∂μ) ≤ Real.exp E - 1 := by
    calc
      _ ≤ ∫ x, Real.exp (V₂ x) - 1 ∂μ := integral_mono hJ₂ (hE₂.sub (integrable_const _)) hJ₂_le
      _ = (∫ x, Real.exp (V₂ x) ∂μ) - 1 := by
        rw [integral_sub hE₂ (integrable_const _), integral_const]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      _ ≤ _ := sub_le_sub_right (hBound n (by positivity) (by positivity) hs hT) _
  have hJLp := (memLp_two_iff_integrable_sq hJ.aestronglyMeasurable).mpr hJ₂
  have hψLp := (memLp_two_iff_integrable_sq hψm.aestronglyMeasurable).mpr hψ₂
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ hJ₀) (ae_of_all μ hψ₀)
    (show MemLp J (ENNReal.ofReal 2) μ from by simpa using hJLp)
    (show MemLp ψ (ENNReal.ofReal 2) μ from by simpa using hψLp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  have hJP : Integrable (fun x ↦ J x * ψ x) μ := hJLp.integrable_mul hψLp
  have hG := integrable_mul_normalizedPositiveDensityLaw volume hgM hg hg₀ (hQ ▸ hJP)
  rw [← hQ] at hG
  have hAbs : Integrable (fun x ↦ |f x - g x| * ψ x) := by
    have h := (hfψ.sub hgψ).abs
    simp_rw [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (hψ₀ _)] at h
    exact h
  have hLe : (∫ x in U, |f x - g x| * ψ x) ≤ ∫ x, g x * (J x * ψ x) := by
    refine (setIntegral_mono_on hAbs.integrableOn hG.1.integrableOn
      (measurableSet_openPathIncrementCube _ _) ?_).trans
      (setIntegral_le_integral hG.1 (ae_of_all _ fun x ↦ by positivity [(hg₀ x).le, hJ₀ x, hψ₀ x]))
    intro x hx
    have h := mul_le_mul_of_nonneg_right
      (abs_scaledOpenPathCompensatedDensity_sub_le_clippedCubicEnvelope hW hL hLip hCubic hx) (hψ₀ x)
    exact h.trans_eq (by change (J x * g x) * ψ x = g x * (J x * ψ x); ring)
  apply (div_le_iff₀ hZ).mpr
  rw [hG.2] at hLe
  change _ ≤ Z * ∫ x, J x * ψ x ∂μ at hLe
  rw [mul_comm Z] at hLe
  exact hLe.trans (mul_le_mul_of_nonneg_right
    (hCS.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hJ₂int) (Real.sqrt_nonneg _))) hZ.le)

end NHBandPoisson
