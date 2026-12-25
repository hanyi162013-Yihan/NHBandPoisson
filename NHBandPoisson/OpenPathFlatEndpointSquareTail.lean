module

public import NHBandPoisson.OpenPathFlatEndpointSecondMoment
public import NHBandPoisson.OpenPathCompensatedSqrtLogWidth

/-! Fourth moments control the weighted exterior of the central cube. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace NHBandPoisson

theorem integral_openPathFlatQuadraticIncrementLaw_mul_endpointSquare_sq {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
    Integrable (fun x : Fin (n + 1) → ℝ ↦ openPathScaledEndpointSquare x ^ 2) μ ∧
    (∫ x : Fin (n + 1) → ℝ, openPathScaledEndpointSquare x ^ 2 ∂μ) =
      3 * ((openPathFlatEndpointVariance q 1 n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
  intro Q
  let X := Fin (n + 1) → ℝ
  let S (x : X) := ∑ i, x i
  let d := openPathFlatEndpointVariance q 1 n
  let M : ℝ := (n + 1 : ℕ)
  let f (u : ℝ) := u ^ 4 / M ^ 2
  have hS : Measurable S := by unfold S X; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hMap : Q.map S = gaussianReal 0 d := openPathFlatQuadraticIncrementLaw_map_ofLp_sum hq hq' n
  have hΦ (x : X) : openPathScaledEndpointSquare x ^ 2 = f (S x) := by
    unfold openPathScaledEndpointSquare f S M
    rw [div_pow]
    ring
  have hInt : Integrable f (gaussianReal 0 d) := by
    have h := (gaussianReal_centered_ordinary_moments 0 d).1
    simp only [sub_zero] at h
    exact h.div_const _
  have hI : Integrable (fun x : X ↦ openPathScaledEndpointSquare x ^ 2) Q := by
    simp_rw [hΦ]
    exact (integrable_map_measure hf.aestronglyMeasurable hS.aemeasurable).mp (hMap.symm ▸ hInt)
  have hVal : (∫ x : X, openPathScaledEndpointSquare x ^ 2 ∂Q) = 3 * ((d : ℝ) / M) ^ 2 := by
    simp_rw [hΦ]
    rw [← integral_map hS.aemeasurable hf.aestronglyMeasurable, hMap]
    unfold f
    rw [integral_div]
    have h := (gaussianReal_centered_ordinary_moments 0 d).2.2.2.2
    simp only [sub_zero] at h
    rw [h, div_pow, ← mul_div_assoc]
  exact ⟨hI, hVal⟩

theorem integral_openPathFlatGaussianWeight_mul_endpointSquare_sq {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    Integrable (fun x : Fin (n + 1) → ℝ ↦ openPathFlatGaussianWeight q x * openPathScaledEndpointSquare x ^ 2) ∧
    (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x * openPathScaledEndpointSquare x ^ 2) =
      (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x) *
        (3 * ((openPathFlatEndpointVariance q 1 n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2) := by
  let X := Fin (n + 1) → ℝ
  let Q := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
  obtain ⟨hI, hVal⟩ := integral_openPathFlatQuadraticIncrementLaw_mul_endpointSquare_sq hq hq' n
  change Integrable (fun x : X ↦ openPathScaledEndpointSquare x ^ 2) Q at hI
  change (∫ x : X, openPathScaledEndpointSquare x ^ 2 ∂Q) = _ at hVal
  have hg := integrable_openPathFlatGaussianWeight hq hq' n
  have hQ : Q = (normalizedPositiveDensityLaw volume (openPathFlatGaussianWeight q)
      (measurable_openPathFlatGaussianWeight q n) hg (fun _ ↦ Real.exp_pos _) : Measure X) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq' n hg
  have h := integrable_mul_normalizedPositiveDensityLaw (volume : Measure X)
    (measurable_openPathFlatGaussianWeight q n) hg (fun _ ↦ Real.exp_pos _) (hQ ▸ hI)
  rw [← hQ, hVal] at h
  exact h

theorem setIntegral_openPathFlatGaussianWeight_cube_compl_mul_endpointSquare_le
    {q T D : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hT : 0 ≤ T) (hD : 0 < D) (n : ℕ) :
    let g := openPathFlatGaussianWeight (n := n) q
    let M : ℝ := (n + 1 : ℕ)
    let a := 2 * (1 - q) / 9
    (∫ x in (openPathIncrementCube n T)ᶜ, g x * openPathScaledEndpointSquare x) ≤
      (2 * M * D * Real.exp (-(a * T ^ 2 / 4)) + 3 * ((openPathFlatEndpointVariance q 1 n : ℝ) / M) ^ 2 / D) *
        (∫ x, g x) := by
  intro g M a
  let U := (openPathIncrementCube n T)ᶜ
  let Φ := openPathScaledEndpointSquare (n := n)
  let Z := ∫ x, g x
  have hU : MeasurableSet U := (measurableSet_openPathIncrementCube n T).compl
  have hg := integrable_openPathFlatGaussianWeight hq hq' n
  have hI := (integral_openPathFlatGaussianWeight_mul_endpointSquare hq hq' n).1
  have hJ := integral_openPathFlatGaussianWeight_mul_endpointSquare_sq hq hq' n
  have hgpos (x : Fin (n + 1) → ℝ) : 0 ≤ g x := (Real.exp_pos _).le
  have hVal : (∫ x in U, g x) ≤ 2 * M * Real.exp (-(a * T ^ 2 / 4)) * Z := by
    have h := setIntegral_openPathWidenedGaussianWeight_cube_compl_le hq hq' (b := 0) le_rfl
      (by norm_num) hT n
    simpa only [openPathWidenedGaussianWeight, sub_zero, Real.sqrt_one, one_smul, zero_mul, zero_sub] using h
  have hDom (x : Fin (n + 1) → ℝ) (_ : x ∈ U) : g x * Φ x ≤ D * g x + (g x * Φ x ^ 2) / D := by
    have hLe : Φ x ≤ D + Φ x ^ 2 / D := by
      have h₁ : Φ x * D ≤ D * D + Φ x ^ 2 := by
        nlinarith only [sq_nonneg (Φ x - D), sq_nonneg D, sq_nonneg (Φ x)]
      exact (le_div_iff₀ hD).mpr h₁ |>.trans_eq (by rw [add_div, mul_div_cancel_right₀ _ hD.ne'])
    exact (mul_le_mul_of_nonneg_left hLe (hgpos x)).trans_eq (by ring)
  calc
    _ ≤ ∫ x in U, D * g x + g x * Φ x ^ 2 / D :=
      setIntegral_mono_on hI.integrableOn ((hg.const_mul _).add (hJ.1.div_const _)).integrableOn hU hDom
    _ = D * (∫ x in U, g x) + (∫ x in U, g x * Φ x ^ 2) / D := by
      rw [integral_add (hg.const_mul _).integrableOn (hJ.1.div_const _).integrableOn,
        integral_const_mul, integral_div]
    _ ≤ D * (2 * M * Real.exp (-(a * T ^ 2 / 4)) * Z) +
        (∫ x, g x * Φ x ^ 2) / D :=
      add_le_add (mul_le_mul_of_nonneg_left hVal hD.le)
        (div_le_div_of_nonneg_right
          (setIntegral_le_integral hJ.1 (ae_of_all _ fun x ↦ mul_nonneg (hgpos x) (sq_nonneg _))) hD.le)
    _ = _ := by
      change _ = (2 * M * D * Real.exp (-(a * T ^ 2 / 4)) +
        3 * ((openPathFlatEndpointVariance q 1 n : ℝ) / M) ^ 2 / D) * Z
      rw [hJ.2]
      ring

end NHBandPoisson
