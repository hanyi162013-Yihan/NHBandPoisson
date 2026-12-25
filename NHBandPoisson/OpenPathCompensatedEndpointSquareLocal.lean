module

public import NHBandPoisson.OpenPathCompensatedLocalIntegrals
public import NHBandPoisson.OpenPathFlatEndpointSecondMoment

/-! Weighted Gaussian comparison for the endpoint square in the central cube. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

theorem setIntegral_abs_scaledOpenPathCompensatedDensity_sub_gaussian_mul_endpointSquare_le
    {q r W L A R : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 < W) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hR : 0 ≤ R) (hRad : 1 ≤ Real.sqrt W * R)
    {n : ℕ} {H : (Fin (n + 1) → ℝ) → ℝ} (hH : Measurable H)
    (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|)
    (hCubic : ∀ y : Fin (n + 1) → ℝ, (∀ i, |y i| ≤ R) →
      |openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2| ≤
        A * R * ∑ i, y i ^ 2)
    (hb : openPathLocalPrecisionDecrease q A L R ≤ 1 / 2) :
    let U := openPathIncrementCube n (Real.sqrt W * R)
    let f := scaledOpenPathCompensatedDensity q r W H
    let g := openPathFlatGaussianWeight (n := n) q
    let Φ := openPathScaledEndpointSquare (n := n)
    let b := openPathLocalPrecisionDecrease q A L R
    let M : ℝ := (n + 1 : ℕ)
    IntegrableOn (fun x ↦ f x * Φ x) U ∧
      (∫ x in U, |f x - g x| * Φ x) ≤
        (Real.exp (openPathLocalGaussianLoss q A L * M * R) / (1 - b) - 1) * (∫ x, g x * Φ x) := by
  intro U f g Φ b M
  let d := (L / 2) * M * R
  let w := openPathWidenedGaussianWeight (n := n) q b
  let B (x : Fin (n + 1) → ℝ) := Real.exp d * (w x * Φ x) - g x * Φ x
  have hU : MeasurableSet U := measurableSet_openPathIncrementCube n _
  have hB : 0 ≤ b := by unfold b openPathLocalPrecisionDecrease; positivity
  have hb₁ : b < 1 := hb.trans_lt (by norm_num)
  have hg := (integral_openPathFlatGaussianWeight_mul_endpointSquare hq hq' n).1
  have hw := integrable_openPathWidenedGaussianWeight_mul_endpointSquare hq hq' hb₁ n
  have hInt : Integrable B := (hw.const_mul _).sub hg
  have hd : 0 ≤ d := by unfold d; positivity
  have hΦ (x : Fin (n + 1) → ℝ) : 0 ≤ Φ x := openPathScaledEndpointSquare_nonneg x
  have hfM : Measurable f := measurable_scaledOpenPathCompensatedDensity q r W hH
  have hgM : Measurable g := measurable_openPathFlatGaussianWeight q n
  have hΦM : Measurable Φ := by unfold Φ openPathScaledEndpointSquare; fun_prop
  have hD (x : Fin (n + 1) → ℝ) (hx : x ∈ U) : |f x - g x| * Φ x ≤ B x := by
    have h := abs_scaledOpenPathCompensatedDensity_sub_le_widenedGaussian hq hq' hW hL hA hR hRad
      hLip hCubic hb₁.le hx
    exact (mul_le_mul_of_nonneg_right h (hΦ x)).trans_eq (by unfold B; ring)
  have hDiff : IntegrableOn (fun x ↦ |f x - g x| * Φ x) U := by
    refine hInt.integrableOn.mono' ((continuous_abs.measurable.comp (hfM.sub hgM)).mul hΦM).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hΦ x))]
    exact hD x hx
  have hFI : IntegrableOn (fun x ↦ f x * Φ x) U := by
    refine (hDiff.add hg.integrableOn).mono' (hfM.mul hΦM).aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (show 0 ≤ f x from (Real.exp_pos _).le) (hΦ x))]
    change f x * Φ x ≤ |f x - g x| * Φ x + g x * Φ x
    have h := mul_le_mul_of_nonneg_right (le_abs_self (f x - g x)) (hΦ x)
    linarith only [h, show (f x - g x) * Φ x = f x * Φ x - g x * Φ x by ring]
  have hPos (x : Fin (n + 1) → ℝ) : 0 ≤ B x := by
    have hQ : 0 ≤ x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x) :=
      (mul_nonneg (by positivity : 0 ≤ 2 * (1 - q) / 9)
        (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (x i))).trans
          (openPathFlatPrecision_quadratic_ge hq hq'.le n x)
    have h : 0 ≤ Real.exp d * w x - g x := by
      unfold w g openPathFlatGaussianWeight
      rw [openPathWidenedGaussianWeight_eq_exp q b hb₁.le, ← Real.exp_add]
      have hProd := mul_nonneg hB hQ
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hProd, hd]))
    have hEq : B x = (Real.exp d * w x - g x) * Φ x := by unfold B; ring
    rw [hEq]
    exact mul_nonneg h (hΦ x)
  refine ⟨hFI, ?_⟩
  calc
    _ ≤ ∫ x in U, B x := setIntegral_mono_on hDiff hInt.integrableOn hU hD
    _ ≤ ∫ x, B x := setIntegral_le_integral hInt (ae_of_all _ hPos)
    _ = Real.exp d * (∫ x, w x * Φ x) - (∫ x, g x * Φ x) := by
      unfold B
      rw [integral_sub (hw.const_mul _) hg, integral_const_mul]
    _ ≤ Real.exp d * ((Real.exp (b * M) / (1 - b)) * (∫ x, g x * Φ x)) - (∫ x, g x * Φ x) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left
        (integral_openPathWidenedGaussianWeight_mul_endpointSquare_le (q := q) hB hb n)
        (Real.exp_pos _).le) _
    _ = _ := by
      have hCoeff : d + b * M = openPathLocalGaussianLoss q A L * M * R := by
        unfold b d openPathLocalPrecisionDecrease openPathLocalGaussianLoss
        ring
      rw [← hCoeff, Real.exp_add]
      ring

end NHBandPoisson
