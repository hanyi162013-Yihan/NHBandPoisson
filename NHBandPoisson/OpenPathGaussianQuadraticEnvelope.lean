module

public import NHBandPoisson.OpenPathGaussianPrecisionScaling
public import NHBandPoisson.NormalizedPositiveDensityTestIntegrable
public import NHBandPoisson.PositiveDensityMoments

/-! A small quadratic perturbation of the exact open Gaussian has
an exponential moment controlled by its precision and dimension. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem openPathFlatGaussian_exp_sum_sq_le {q b : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hb : 0 ≤ b) (hGap : 2 * b / (2 * (1 - q) / 9) ≤ 1 / 2) (n : ℕ) :
    let a := 2 * (1 - q) / 9
    let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
    let ψ (x : Fin (n + 1) → ℝ) := Real.exp (b * ∑ i, x i ^ 2)
    Integrable ψ μ ∧ (∫ x, ψ x ∂μ) ≤ Real.exp ((2 * b / a) * ((n + 1 : ℕ) : ℝ)) := by
  intro a μ ψ
  let u := 2 * b / a
  let g := openPathFlatGaussianWeight (n := n) q
  let E := openPathWidenedGaussianWeight (n := n) q u
  let Z := ∫ x, g x
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq']
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 / 2 := hGap
  have hu₁ : u < 1 := hu'.trans_lt (by norm_num)
  have hgM : Measurable g := measurable_openPathFlatGaussianWeight q n
  have hgI : Integrable g := integrable_openPathFlatGaussianWeight hq hq' n
  have hg₀ (x : Fin (n + 1) → ℝ) : 0 < g x := Real.exp_pos _
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume hgM hgI hg₀
  have hμ : μ = (normalizedPositiveDensityLaw volume g hgM hgI hg₀ : Measure _) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq' n hgI
  have hψM : Measurable ψ := by unfold ψ; fun_prop
  have hE : Integrable E := integrable_openPathWidenedGaussianWeight hq hq' hu₁ n
  have hPoint (x : Fin (n + 1) → ℝ) : g x * ψ x ≤ E x := by
    change openPathFlatGaussianWeight q x * Real.exp (b * ∑ i, x i ^ 2) ≤ openPathWidenedGaussianWeight q u x
    rw [openPathFlatGaussianWeight, ← Real.exp_add, openPathWidenedGaussianWeight_eq_exp q u hu₁.le]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (openPathFlatPrecision_quadratic_ge hq hq'.le n x)
      (div_nonneg hu (by norm_num : (0 : ℝ) ≤ 2))
    have he : a * (u / 2) = b := by unfold u; field_simp [ha.ne']
    have h' : b * (∑ i, x i ^ 2) ≤
        (u / 2) * (x ⬝ᵥ openPathFlatPrecision q n *ᵥ x) := by
      change (a * (∑ i, x i ^ 2)) * (u / 2) ≤ _ at h
      rw [show (a * (∑ i, x i ^ 2)) * (u / 2) = (a * (u / 2)) * (∑ i, x i ^ 2) by ring, he] at h
      exact h.trans_eq (mul_comm _ _)
    linarith only [h', show -(1 - u) * (x ⬝ᵥ openPathFlatPrecision q n *ᵥ x) / 2 =
      -(x ⬝ᵥ openPathFlatPrecision q n *ᵥ x) / 2 + (u / 2) * (x ⬝ᵥ openPathFlatPrecision q n *ᵥ x) by ring]
  have hI : Integrable (fun x ↦ g x * ψ x) := hE.mono' (hgM.mul hψM).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (mul_nonneg (hg₀ x).le (Real.exp_pos _).le)]; exact hPoint x)
  refine ⟨hμ ▸ (integrable_normalizedPositiveDensityLaw_iff volume hgM hgI hg₀ ψ).mpr hI, ?_⟩
  rw [hμ, integral_normalizedPositiveDensityLaw_eq_div volume hgM hgI hg₀ ψ]
  exact (div_le_iff₀ hZ).mpr ((integral_mono hI hE hPoint).trans (integral_openPathWidenedGaussianWeight_le hu hu' n))

theorem tendsto_openPathFlatGaussian_exp_quadraticEnvelope
    {q c A : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (m : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hδL : Tendsto δ atTop (𝓝 0))
    (hδM : Tendsto (fun n ↦ δ n * ((m n + 1 : ℕ) : ℝ)) atTop (𝓝 0)) :
    let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)
    let E (n : ℕ) (x : Fin (m n + 1) → ℝ) := δ n * (c + A * ∑ i, x i ^ 2)
    (∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (E n x)) (μ n)) ∧
      Tendsto (fun n ↦ ∫ x, Real.exp (E n x) ∂μ n) atTop (𝓝 1) := by
  intro μ E
  let a := 2 * (1 - q) / 9
  let b (n : ℕ) := δ n * A
  let f (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.exp (E n x)
  let s (n : ℕ) := Real.exp (δ n * c + (2 * b n / a) * ((m n + 1 : ℕ) : ℝ))
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq']
  have hs : Tendsto s atTop (𝓝 1) := by
    have h := (hδL.mul_const c).add (hδM.const_mul (2 * A / a))
    simp only [zero_mul, mul_zero, add_zero] at h
    have he := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at he
    exact he.congr fun n ↦ by
      change Real.exp (δ n * c + (2 * A / a) * (δ n * ((m n + 1 : ℕ) : ℝ))) = s n
      unfold s b
      congr 1
      ring
  have hGap : ∀ᶠ n in atTop, 2 * b n / a ≤ 1 / 2 := by
    have h := ((hδL.mul_const A).const_mul (2 : ℝ)).div_const a
    simp only [zero_mul, mul_zero, zero_div] at h
    exact (h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hn ↦ hn.le
  have hPoint : ∀ᶠ n in atTop, Integrable (f n) (μ n) ∧ (∫ x, f n x ∂μ n) ≤ s n := by
    filter_upwards [hGap] with n hn
    have h := openPathFlatGaussian_exp_sum_sq_le hq hq' (mul_nonneg (hδ n) hA) hn (m n)
    have he (x : Fin (m n + 1) → ℝ) : f n x = Real.exp (δ n * c) * Real.exp (b n * ∑ i, x i ^ 2) := by
      unfold f E b
      rw [← Real.exp_add]
      congr 1
      ring
    refine ⟨(h.1.const_mul (Real.exp (δ n * c))).congr (ae_of_all _ fun x ↦ (he x).symm), ?_⟩
    simp_rw [he]
    rw [integral_const_mul]
    unfold s
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le
  refine ⟨hPoint.mono (fun _ h ↦ h.1), ?_⟩
  have hLower : ∀ᶠ n in atTop, 1 ≤ ∫ x, f n x ∂μ n := by
    filter_upwards [hPoint] with n hn
    let N := openPathFlatQuadraticIncrementLaw q 1 (m n)
    let _ : IsProbabilityMeasure N := by unfold N openPathFlatQuadraticIncrementLaw; infer_instance
    let _ : IsProbabilityMeasure (μ n) :=
      (Measure.isProbabilityMeasure_map_iff (MeasurableEquiv.toLp 2 (Fin (m n + 1) → ℝ)).symm.measurable.aemeasurable).mpr
        (show IsProbabilityMeasure N from inferInstance)
    have h := integral_mono (integrable_const (1 : ℝ)) hn.1 fun x ↦ Real.one_le_exp (by unfold E; positivity [hδ n])
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs hLower (hPoint.mono fun _ h ↦ h.2)

end NHBandPoisson
