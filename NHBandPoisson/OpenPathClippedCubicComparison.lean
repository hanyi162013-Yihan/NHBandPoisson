module

public import NHBandPoisson.OpenPathClippedCubicEnvelope
public import NHBandPoisson.OpenPathCompensatedQuantitativeTV
public import NHBandPoisson.PositiveDensityMoments

/-! Use the local sum-of-cubes error inside the central increment cube. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

theorem abs_scaledOpenPathCompensatedDensity_sub_le_clippedCubicEnvelope
    {q r W L A T : ℝ} (hW : 0 < W) (_hL : 0 ≤ L)
    {n : ℕ} {H : (Fin (n + 1) → ℝ) → ℝ}
    (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|)
    (hCubic : ∀ y : Fin (n + 1) → ℝ, (∀ i, |y i| ≤ T / Real.sqrt W) →
      |openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2| ≤
        A * ∑ i, |y i| ^ 3)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ openPathIncrementCube n T) :
    |scaledOpenPathCompensatedDensity q r W H x - openPathFlatGaussianWeight q x| ≤
      (Real.exp (openPathClippedCubicEnvelope A L (Real.sqrt W) T x) - 1) * openPathFlatGaussianWeight q x := by
  let s := Real.sqrt W
  let y (i : Fin (n + 1)) := s⁻¹ * x i
  let Q := (x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) / 2
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hx' (i : Fin (n + 1)) : |x i| ≤ T := mem_openPathIncrementCube.mp hx i
  have hy (i : Fin (n + 1)) : |y i| ≤ T / s := by
    unfold y
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
    exact (mul_le_mul_of_nonneg_left (hx' i) (inv_nonneg.mpr hs.le)).trans_eq (by ring)
  have he : W * ((y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2) = Q := by
    have h := width_mul_openFlatQuadraticForm_scale hW q n x
    change W * (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) = _ at h
    unfold Q
    rw [← h]
    ring
  have hS : W * (s⁻¹) ^ 3 = s⁻¹ := by
    rw [← show s ^ 2 = W from Real.sq_sqrt hW.le]
    field_simp [hs.ne']
  have h₃ : W * (A * ∑ i, |y i| ^ 3) = (A / s) * ∑ i, |x i| ^ 3 := by
    simp only [y, abs_mul, abs_of_pos (inv_pos.mpr hs), mul_pow, ← Finset.mul_sum]
    rw [show W * (A * ((s⁻¹) ^ 3 * ∑ i, |x i| ^ 3)) =
      (W * (s⁻¹) ^ 3) * A * ∑ i, |x i| ^ 3 by ring, hS]
    ring
  have h₁ : L * (∑ i, |y i|) = (L / s) * ∑ i, |x i| := by
    simp only [y, abs_mul, abs_of_pos (inv_pos.mpr hs), ← Finset.mul_sum]
    ring
  have hC := mul_le_mul_of_nonneg_left (hCubic y hy) hW.le
  rw [h₃] at hC
  have hH := hLip y
  rw [h₁] at hH
  have hV : |(-W * openPathCompensatedEnergy q r y + (H y - H 0)) - (-Q)| ≤
      openPathClippedCubicEnvelope A L s T x := by
    rw [← he, show (-W * openPathCompensatedEnergy q r y + (H y - H 0)) -
        (-(W * ((y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2))) =
      (-W) * (openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2) +
        (H y - H 0) by ring, openPathClippedCubicEnvelope]
    simp_rw [min_eq_left (hx' _)]
    exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_mul, abs_neg, abs_of_pos hW]) hH)
  have h := abs_exp_sub_exp_le_of_abs_sub_le hV
  unfold Q at h
  rw [← neg_div] at h
  exact h

theorem exists_setIntegral_abs_scaledOpenPathCompensatedDensity_sub_gaussian_cube_le_clippedCubics
    {q : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ K > (0 : ℝ), ∀ (n : ℕ) {r W L A T : ℝ} (_hW : 0 < W) (_hL : 0 ≤ L) (_hA : 0 ≤ A)
      (_hT : 0 ≤ T) {H : (Fin (n + 1) → ℝ) → ℝ}
      (_hI : Integrable (scaledOpenPathCompensatedDensity q r W H))
      (_hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|)
      (_hCubic : ∀ y : Fin (n + 1) → ℝ, (∀ i, |y i| ≤ T / Real.sqrt W) →
        |openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2| ≤
          A * ∑ i, |y i| ^ 3),
      let s := Real.sqrt W
      let M : ℝ := (n + 1 : ℕ)
      let D := 2 * Real.exp (1 / (2 * (2 * (1 - q) / 9)))
      (∫ x in openPathIncrementCube n T,
        |scaledOpenPathCompensatedDensity q r W H x - openPathFlatGaussianWeight q x|) ≤
        (Real.exp ((M / s) * D * (6 * A + L) + M * (((3 * A * T ^ 2 + L) / s) * K) ^ 2) - 1) *
          (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x) := by
  obtain ⟨K, hK, hBound⟩ := exists_integral_exp_openPathClippedCubicEnvelope_le hq hq'
  refine ⟨K, hK, ?_⟩
  intro n r W L A T hW hL hA hT H hI hLip hCubic s M D
  let X := Fin (n + 1) → ℝ
  let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
  let f := scaledOpenPathCompensatedDensity q r W H
  let g := openPathFlatGaussianWeight (n := n) q
  let V := openPathClippedCubicEnvelope (n := n) A L s T
  let B := M * ((A / s) * T ^ 3 + (L / s) * T)
  let J (x : X) := Real.exp (V x) - 1
  let Z := ∫ x, g x
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  have hg : Integrable g := integrable_openPathFlatGaussianWeight hq₀ hq₁ n
  have hgM : Measurable g := measurable_openPathFlatGaussianWeight q n
  have hP (x : X) : 0 < g x := Real.exp_pos _
  have hQ : μ = (normalizedPositiveDensityLaw volume g hgM hg hP : Measure X) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq₀ hq₁ n hg
  let _ : IsProbabilityMeasure μ := hQ ▸ inferInstance
  have hV : Measurable V := measurable_openPathClippedCubicEnvelope _ _ _ _ _
  have hV₀ (x : X) : 0 ≤ V x := openPathClippedCubicEnvelope_nonneg hA hL hs hT x
  have hB (x : X) : |V x| ≤ B := (abs_of_nonneg (hV₀ x)).trans_le (openPathClippedCubicEnvelope_le hA hL hs hT x)
  have hExp : Integrable (fun x ↦ Real.exp (V x)) μ := integrable_exp_of_measurable_abs_le hV hB
  have hJ : Integrable J μ := hExp.sub (integrable_const _)
  have hG := integrable_mul_normalizedPositiveDensityLaw volume hgM hg hP (hQ ▸ hJ)
  rw [← hQ] at hG
  have hZ : 0 ≤ Z := integral_nonneg fun x ↦ (hP x).le
  have hPos (x : X) : 0 ≤ g x * J x := mul_nonneg (hP x).le (sub_nonneg.mpr (Real.one_le_exp (hV₀ x)))
  have hPoint (x : X) (hx : x ∈ openPathIncrementCube n T) : |f x - g x| ≤ g x * J x :=
    (abs_scaledOpenPathCompensatedDensity_sub_le_clippedCubicEnvelope hW hL hLip hCubic hx).trans_eq (mul_comm _ _)
  calc
    _ ≤ ∫ x in openPathIncrementCube n T, g x * J x :=
      setIntegral_mono_on (hI.sub hg).abs.integrableOn hG.1.integrableOn (measurableSet_openPathIncrementCube _ _) hPoint
    _ ≤ ∫ x, g x * J x := setIntegral_le_integral hG.1 (ae_of_all _ hPos)
    _ = Z * ((∫ x, Real.exp (V x) ∂μ) - 1) := by
      rw [hG.2]
      unfold J
      rw [integral_sub hExp (integrable_const _), integral_const]
      simp only [Z, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sub_le_sub_right (hBound n hA hL hs hT) 1) hZ).trans_eq (mul_comm _ _)

end NHBandPoisson
