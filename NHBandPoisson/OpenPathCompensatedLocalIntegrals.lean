module

public import NHBandPoisson.OpenPathCompensatedLocalGaussian

/-! Integrated local comparisons for the central cube and its shells. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

def openPathLocalGaussianLoss (q A L : ℝ) : ℝ := (2 * A + L) / (2 * (1 - q) / 9) + L / 2

theorem setIntegral_abs_scaledOpenPathCompensatedDensity_sub_gaussian_cube_le
    {q r W L A R : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 < W) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hR : 0 ≤ R) (hRad : 1 ≤ Real.sqrt W * R)
    {n : ℕ} {H : (Fin (n + 1) → ℝ) → ℝ}
    (hI : Integrable (scaledOpenPathCompensatedDensity q r W H))
    (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|)
    (hCubic : ∀ y : Fin (n + 1) → ℝ, (∀ i, |y i| ≤ R) →
      |openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2| ≤
        A * R * ∑ i, y i ^ 2)
    (hb : openPathLocalPrecisionDecrease q A L R ≤ 1 / 2) :
    (∫ x in openPathIncrementCube n (Real.sqrt W * R),
      |scaledOpenPathCompensatedDensity q r W H x - openPathFlatGaussianWeight q x|) ≤
      (Real.exp (openPathLocalGaussianLoss q A L * ((n + 1 : ℕ) : ℝ) * R) - 1) *
        (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x) := by
  let b := openPathLocalPrecisionDecrease q A L R
  let M : ℝ := (n + 1 : ℕ)
  let d := (L / 2) * M * R
  let U := openPathIncrementCube n (Real.sqrt W * R)
  let f := scaledOpenPathCompensatedDensity q r W H
  let g := openPathFlatGaussianWeight (n := n) q
  let w := openPathWidenedGaussianWeight (n := n) q b
  let Z := ∫ x, g x
  have hU : MeasurableSet U := measurableSet_openPathIncrementCube n _
  have hB : 0 ≤ b := by unfold b openPathLocalPrecisionDecrease; positivity
  have hb₁ : b < 1 := hb.trans_lt (by norm_num)
  have hg := integrable_openPathFlatGaussianWeight hq hq' n
  have hw := integrable_openPathWidenedGaussianWeight hq hq' hb₁ n
  have hZ : 0 ≤ Z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hd : 0 ≤ d := by unfold d; positivity
  have hD (x : Fin (n + 1) → ℝ) (hx : x ∈ U) : |f x - g x| ≤ Real.exp d * w x - g x :=
    abs_scaledOpenPathCompensatedDensity_sub_le_widenedGaussian hq hq' hW hL hA hR hRad hLip hCubic hb₁.le hx
  have hPos (x : Fin (n + 1) → ℝ) : 0 ≤ Real.exp d * w x - g x := by
    have hQ : 0 ≤ x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x) :=
      (mul_nonneg (by positivity : 0 ≤ 2 * (1 - q) / 9)
        (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (x i))).trans
          (openPathFlatPrecision_quadratic_ge hq hq'.le n x)
    unfold w g openPathFlatGaussianWeight
    rw [openPathWidenedGaussianWeight_eq_exp q b hb₁.le, ← Real.exp_add]
    have hProd := mul_nonneg hB hQ
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hProd, hd]))
  have hEnv := (hw.const_mul (Real.exp d)).sub hg
  calc
    _ ≤ ∫ x in U, Real.exp d * w x - g x :=
      setIntegral_mono_on (hI.sub hg).abs.integrableOn hEnv.integrableOn hU hD
    _ ≤ ∫ x, Real.exp d * w x - g x :=
      setIntegral_le_integral hEnv (ae_of_all _ hPos)
    _ = Real.exp d * (∫ x, w x) - Z := by
      rw [integral_sub (hw.const_mul _) hg, integral_const_mul]
    _ ≤ Real.exp d * (Real.exp (b * M) * Z) - Z :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left (integral_openPathWidenedGaussianWeight_le (q := q) hB hb n)
        (Real.exp_pos _).le) _
    _ = _ := by
      rw [← mul_assoc, ← Real.exp_add, ← sub_one_mul]
      have hCoeff : d + b * M = openPathLocalGaussianLoss q A L * M * R := by
        unfold b d openPathLocalPrecisionDecrease openPathLocalGaussianLoss
        ring
      rw [hCoeff]

theorem setIntegral_scaledOpenPathCompensatedDensity_shell_le
    {q r W L A R S : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 < W) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hRad : 1 ≤ Real.sqrt W * R)
    {n : ℕ} {H : (Fin (n + 1) → ℝ) → ℝ}
    (hI : Integrable (scaledOpenPathCompensatedDensity q r W H))
    (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|)
    (hCubic : ∀ y : Fin (n + 1) → ℝ, (∀ i, |y i| ≤ R) →
      |openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2| ≤
        A * R * ∑ i, y i ^ 2)
    (hb : openPathLocalPrecisionDecrease q A L R ≤ 1 / 2) :
    (∫ x in openPathIncrementCube n (Real.sqrt W * R) ∩ (openPathIncrementCube n (Real.sqrt W * S))ᶜ,
      scaledOpenPathCompensatedDensity q r W H x) ≤
      (2 * ((n + 1 : ℕ) : ℝ) * Real.exp
        (openPathLocalGaussianLoss q A L * ((n + 1 : ℕ) : ℝ) * R - (2 * (1 - q) / 9) * W * S ^ 2 / 4)) *
        (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x) := by
  let b := openPathLocalPrecisionDecrease q A L R
  let M : ℝ := (n + 1 : ℕ)
  let d := (L / 2) * M * R
  let a := 2 * (1 - q) / 9
  let T := Real.sqrt W * S
  let U := openPathIncrementCube n (Real.sqrt W * R)
  let V := (openPathIncrementCube n T)ᶜ
  let f := scaledOpenPathCompensatedDensity q r W H
  let g := openPathFlatGaussianWeight (n := n) q
  let w := openPathWidenedGaussianWeight (n := n) q b
  let Z := ∫ x, g x
  have hU : MeasurableSet U := measurableSet_openPathIncrementCube n _
  have hV : MeasurableSet V := (measurableSet_openPathIncrementCube n _).compl
  have hB : 0 ≤ b := by unfold b openPathLocalPrecisionDecrease; positivity
  have hb₁ : b < 1 := hb.trans_lt (by norm_num)
  have hw := integrable_openPathWidenedGaussianWeight hq hq' hb₁ n
  have hD (x : Fin (n + 1) → ℝ) (hx : x ∈ U ∩ V) : f x ≤ Real.exp d * w x := by
    have h := abs_scaledOpenPathCompensatedDensity_sub_le_widenedGaussian hq hq' hW hL hA hR hRad hLip hCubic hb₁.le hx.1
    change |f x - g x| ≤ Real.exp d * w x - g x at h
    linarith only [(le_abs_self (f x - g x)).trans h]
  change (∫ x in U ∩ V, f x) ≤ _
  calc
    _ ≤ ∫ x in U ∩ V, Real.exp d * w x :=
      setIntegral_mono_on hI.integrableOn (hw.const_mul _).integrableOn (hU.inter hV) hD
    _ ≤ ∫ x in V, Real.exp d * w x :=
      setIntegral_mono_set (hw.const_mul _).integrableOn
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        Set.inter_subset_right.eventuallyLE
    _ ≤ Real.exp d * ((2 * M * Real.exp (b * M - a * T ^ 2 / 4)) * Z) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_openPathWidenedGaussianWeight_cube_compl_le hq hq' hB hb (mul_nonneg (Real.sqrt_nonneg _) hS) n)
        (Real.exp_pos _).le
    _ = _ := by
      rw [show Real.exp d * ((2 * M * Real.exp (b * M - a * T ^ 2 / 4)) * Z) =
          (2 * M * (Real.exp d * Real.exp (b * M - a * T ^ 2 / 4))) * Z by ring, ← Real.exp_add]
      unfold T a
      rw [mul_pow, Real.sq_sqrt hW.le]
      congr 3
      unfold d b openPathLocalPrecisionDecrease openPathLocalGaussianLoss
      ring

end NHBandPoisson
