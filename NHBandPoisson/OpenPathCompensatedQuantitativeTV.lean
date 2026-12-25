module

public import NHBandPoisson.OpenPathCompensatedCubicError
public import NHBandPoisson.OpenPathCompensatedOuterIntegral

/-! A quantitative comparison of the nonlinear compensated Gibbs law
and the Gaussian with the exact open Hessian. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

theorem width_mul_openFlatQuadraticForm_scale {W : ℝ} (hW : 0 < W)
    (q : ℝ) (n : ℕ) (x : Fin (n + 1) → ℝ) :
    let y (i : Fin (n + 1)) := (Real.sqrt W)⁻¹ * x i
    W * (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) =
      x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x) := by
  intro y
  let s := (Real.sqrt W)⁻¹
  change W * ((s • x) ⬝ᵥ (openPathFlatPrecision q n *ᵥ (s • x))) = _
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  have hs : s ^ 2 = W⁻¹ := by
    unfold s
    rw [inv_pow, Real.sq_sqrt hW.le]
  rw [show W * (s * (s * (x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)))) =
    (W * s ^ 2) * (x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) by ring,
    hs, mul_inv_cancel₀ hW.ne', one_mul]

private theorem abs_scaledOpenPathCompensatedDensity_sub_gaussian_le
    {q r W L E T : ℝ} (hW : 0 < W) (hL : 0 ≤ L)
    {n : ℕ} {H : (Fin (n + 1) → ℝ) → ℝ} (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|)
    (x : Fin (n + 1) → ℝ) :
    let y (i : Fin (n + 1)) := (Real.sqrt W)⁻¹ * x i
    |openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2| ≤ E →
    (∑ i, |y i|) ≤ T →
    |scaledOpenPathCompensatedDensity q r W H x - openPathFlatGaussianWeight q x| ≤
      (Real.exp (W * E + L * T) - 1) * openPathFlatGaussianWeight q x := by
  intro y hEnergy hS
  have he : W * (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) = x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x) :=
    width_mul_openFlatQuadraticForm_scale hW q n x
  apply abs_exp_sub_exp_le_of_abs_sub_le
  change |(-W * openPathCompensatedEnergy q r y + (H y - H 0)) -
    (-(x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) / 2)| ≤ W * E + L * T
  rw [← he, show (-W * openPathCompensatedEnergy q r y + (H y - H 0)) -
    (-(W * (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y))) / 2) =
    (-W) * (openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2) +
      (H y - H 0) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_pos hW]
  exact add_le_add (mul_le_mul_of_nonneg_left hEnergy hW.le)
    ((hLip y).trans (mul_le_mul_of_nonneg_left hS hL))

private theorem scaledOpenPathCompensated_tvDist_le_of_region
    {q r W L R B d : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3)
    (hW : 1 ≤ W) (hR : 0 ≤ R) (hR' : R ≤ 1)
    (hGap : L ≤ (openPathCoercivityConstant q / 4) * Real.sqrt W)
    {n : ℕ} {H : (Fin (n + 1) → ℝ) → ℝ} (hH : Measurable H)
    (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|)
    (hI : Integrable (scaledOpenPathCompensatedDensity q r W H))
    {K : Set (Fin (n + 1) → ℝ)} (hK : MeasurableSet K)
    (hBall : openPathIncrementBall n (Real.sqrt W * R) ⊆ K) (hd : 0 ≤ d)
    (hDiff : ∀ x ∈ K, |scaledOpenPathCompensatedDensity q r W H x - openPathFlatGaussianWeight q x| ≤
      (Real.exp d - 1) * openPathFlatGaussianWeight q x)
    (hOuter :
      let e := openPathOuterLaplaceEnvelope (n := n) (openPathCoercivityConstant q) (Real.sqrt W * R)
      Integrable e ∧ (∫ x, e x) / (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x) ≤
        Real.exp (B * ((n + 1 : ℕ) : ℝ) - (openPathCoercivityConstant q / 2) * (Real.sqrt W * R) ^ 2)) :
    tvDist (scaledOpenPathCompensatedProbabilityLaw q r W H hH hI : Measure (Fin (n + 1) → ℝ))
      ((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)) ≤
        2 * (Real.exp d - 1) +
          4 * Real.exp (B * ((n + 1 : ℕ) : ℝ) - (openPathCoercivityConstant q / 2) * W * R ^ 2) := by
  let M : ℝ := (n + 1 : ℕ)
  let C := openPathCoercivityConstant q
  let s := Real.sqrt W
  let f := scaledOpenPathCompensatedDensity q r W H
  let g := openPathFlatGaussianWeight (n := n) q
  let e := openPathOuterLaplaceEnvelope (n := n) C (s * R)
  let Z := ∫ x, g x
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have hq₁ : q < 1 := by linarith only [hq']
  have hS : 0 ≤ s := Real.sqrt_nonneg _
  have hg : Measurable g := measurable_openPathFlatGaussianWeight q n
  have hgI : Integrable g := integrable_openPathFlatGaussianWeight hq hq₁ n
  have hZ : 0 < Z := integral_pos_of_measurable_pos _ hg hgI (fun _ ↦ Real.exp_pos _)
  have hAbs : Integrable (fun x ↦ |f x - g x|) := (hI.sub hgI).abs
  have hIn : (∫ x in K, |f x - g x|) ≤ (Real.exp d - 1) * Z := by
    calc
      _ ≤ ∫ x in K, (Real.exp d - 1) * g x :=
        setIntegral_mono_on hAbs.integrableOn (hgI.const_mul _).integrableOn hK hDiff
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hgI (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
          (sub_nonneg.mpr (Real.one_le_exp hd))
  have he (x : Fin (n + 1) → ℝ) : 0 ≤ e x := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hExt : (∫ x in Kᶜ, |f x - g x|) ≤ 2 * ∫ x, e x := by
    calc
      _ ≤ ∫ x in Kᶜ, 2 * e x := by
        apply setIntegral_mono_on hAbs.integrableOn (hOuter.1.const_mul _).integrableOn hK.compl
        intro x hx
        have hf := scaledOpenPathCompensatedDensity_le_outerEnvelope_of_not_mem_ball hq hq' hr hr' hW hGap
          (mul_nonneg hS hR) (mul_le_of_le_one_right hS hR') hLip (fun hy ↦ hx (hBall hy))
        have hg' := openPathFlatGaussianWeight_le_outerEnvelope_of_not_mem_ball hq hq'
          (fun hy ↦ hx (hBall hy))
        rw [two_mul]
        exact (abs_sub _ _).trans (by
          rw [abs_of_pos (show 0 < f x from Real.exp_pos _), abs_of_pos (show 0 < g x from Real.exp_pos _)]
          exact add_le_add hf hg')
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hOuter.1 (ae_of_all _ he)) (by norm_num)
  have hAll : (∫ x, |f x - g x|) ≤ (Real.exp d - 1) * Z + 2 * ∫ x, e x := by
    rw [← integral_add_compl hK hAbs]
    exact add_le_add hIn hExt
  rw [openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq₁ n hgI]
  have hTV := tvDist_normalizedPositiveDensityLaw_le volume
    (measurable_scaledOpenPathCompensatedDensity q r W hH) hg hI hgI (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _)
  refine hTV.trans ?_
  have hES : (Real.sqrt W * R) ^ 2 = W * R ^ 2 := by
    rw [mul_pow]
    exact congrArg (· * R ^ 2) (Real.sq_sqrt hWp.le)
  have hO : (∫ x, e x) / Z ≤ Real.exp (B * M - (C / 2) * W * R ^ 2) :=
    hOuter.2.trans_eq (by simp only [hES, mul_assoc, C, M])
  calc
    _ ≤ (2 * ((Real.exp d - 1) * Z + 2 * ∫ x, e x)) / Z :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAll (by norm_num)) hZ.le
    _ = 2 * (Real.exp d - 1) + 4 * ((∫ x, e x) / Z) := by
      field_simp [hZ.ne']
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hO (by norm_num))

theorem scaled_coords_abs_le_of_mem_cube {n : ℕ} {W R : ℝ} (hW : 0 < W)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ openPathIncrementCube n (Real.sqrt W * R)) (i : Fin (n + 1)) :
    |(Real.sqrt W)⁻¹ * x i| ≤ R := by
  have hs := Real.sqrt_pos.mpr hW
  rw [abs_mul, abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul]
  exact (div_le_iff₀ hs).mpr ((mem_openPathIncrementCube.mp hx i).trans_eq (mul_comm _ _))

private theorem sum_abs_le_card_mul_of_abs_le {n : ℕ} {R : ℝ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ i, |x i| ≤ R) : (∑ i, |x i|) ≤ ((n + 1 : ℕ) : ℝ) * R := by
  calc
    _ ≤ ∑ _ : Fin (n + 1), R := Finset.sum_le_sum (fun i _ ↦ hx i)
    _ = _ := by simp [nsmul_eq_mul]

private theorem sum_sq_scaled_le_of_mem_ball {n : ℕ} {W R : ℝ} (hW : 0 < W)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ openPathIncrementBall n (Real.sqrt W * R)) :
    (∑ i, ((Real.sqrt W)⁻¹ * x i) ^ 2) ≤ R ^ 2 := by
  have hs : 0 ≤ W⁻¹ := inv_nonneg.mpr hW.le
  have hScale : (Real.sqrt W * R) ^ 2 = W * R ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hW.le]
  change (∑ i, x i ^ 2) ≤ (Real.sqrt W * R) ^ 2 at hx
  rw [hScale] at hx
  simp only [mul_pow, inv_pow, Real.sq_sqrt hW.le, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hx hs).trans_eq (by rw [← mul_assoc, inv_mul_cancel₀ hW.ne', one_mul])

theorem exists_scaledOpenPathCompensated_tvDist_le {q r : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) :
    ∃ A > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ {n : ℕ} {W L R : ℝ}, ∀ (hW : 1 ≤ W), 0 ≤ L →
      0 ≤ R → R ≤ 1 → ∀ (hGap : L ≤ (openPathCoercivityConstant q / 4) * Real.sqrt W)
      (H : (Fin (n + 1) → ℝ) → ℝ) (hH : Measurable H)
      (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|),
      let hGap' : L ≤ (openPathCoercivityConstant q / 2) * Real.sqrt W :=
        hGap.trans (mul_le_mul_of_nonneg_right
          (by linarith only [(openPathCoercivityConstant_pos hq').le]) (Real.sqrt_nonneg _))
      let hI := integrable_scaledOpenPathCompensatedDensity hq hq' hr hr' hW hGap' hH hLip
      let M : ℝ := (n + 1 : ℕ)
      let d := W * A * M * R ^ 3 + L * M * R
      tvDist (scaledOpenPathCompensatedProbabilityLaw q r W H hH hI : Measure (Fin (n + 1) → ℝ))
        ((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)) ≤
          2 * (Real.exp d - 1) +
            4 * Real.exp (B * M - (openPathCoercivityConstant q / 2) * W * R ^ 2) := by
  obtain ⟨A, hA, hCubic⟩ := exists_openPathCompensatedEnergy_cubic_error
  obtain ⟨B, hB, hOut⟩ := exists_integral_openPathOuterLaplaceEnvelope_div_le hq hq'
  refine ⟨A, hA, B, hB, ?_⟩
  intro n W L R hW hL hR hR' hGap H hH hLip hGap' hI M d
  have hq₁ : q ≤ 1 := by linarith only [hq']
  have hr₁ : r ≤ 1 := by linarith only [hr']
  have hWp := zero_lt_one.trans_le hW
  have hR₀ := mul_nonneg (Real.sqrt_nonneg W) hR
  refine scaledOpenPathCompensated_tvDist_le_of_region hq hq' hr hr' hW hR hR' hGap hH hLip hI
    (measurableSet_openPathIncrementCube n _) (openPathIncrementBall_subset_cube hR₀)
    (by unfold d; positivity) ?_ (hOut n _)
  intro x hx
  let y (i : Fin (n + 1)) := (Real.sqrt W)⁻¹ * x i
  have hy : ∀ i, |y i| ≤ R := scaled_coords_abs_le_of_mem_cube hWp hx
  have hE := hCubic q r R ⟨hq, hq₁⟩ ⟨hr, hr₁⟩ hR hR' y hy
  have hd : W * (A * M * R ^ 3) + L * (M * R) = d := by unfold d; ring
  rw [← hd]
  exact abs_scaledOpenPathCompensatedDensity_sub_gaussian_le hWp hL hLip x hE (sum_abs_le_card_mul_of_abs_le hy)

theorem exists_scaledOpenPathCompensated_tvDist_le_ball {q r : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) :
    ∃ A > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ {n : ℕ} {W L R : ℝ}, ∀ (hW : 1 ≤ W), 0 ≤ L →
      0 ≤ R → R ≤ 1 → ∀ (hGap : L ≤ (openPathCoercivityConstant q / 4) * Real.sqrt W)
      (H : (Fin (n + 1) → ℝ) → ℝ) (hH : Measurable H)
      (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|),
      let hGap' : L ≤ (openPathCoercivityConstant q / 2) * Real.sqrt W :=
        hGap.trans (mul_le_mul_of_nonneg_right
          (by linarith only [(openPathCoercivityConstant_pos hq').le]) (Real.sqrt_nonneg _))
      let hI := integrable_scaledOpenPathCompensatedDensity hq hq' hr hr' hW hGap' hH hLip
      let M : ℝ := (n + 1 : ℕ)
      let d := W * A * R ^ 3 + L * M * R
      tvDist (scaledOpenPathCompensatedProbabilityLaw q r W H hH hI : Measure (Fin (n + 1) → ℝ))
        ((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)) ≤
          2 * (Real.exp d - 1) +
            4 * Real.exp (B * M - (openPathCoercivityConstant q / 2) * W * R ^ 2) := by
  obtain ⟨A, hA, hCubic⟩ := exists_openPathCompensatedEnergy_cubic_error_sumSquares
  obtain ⟨B, hB, hOut⟩ := exists_integral_openPathOuterLaplaceEnvelope_div_le hq hq'
  refine ⟨A, hA, B, hB, ?_⟩
  intro n W L R hW hL hR hR' hGap H hH hLip hGap' hI M d
  have hq₁ : q ≤ 1 := by linarith only [hq']
  have hr₁ : r ≤ 1 := by linarith only [hr']
  have hWp := zero_lt_one.trans_le hW
  have hR₀ := mul_nonneg (Real.sqrt_nonneg W) hR
  refine scaledOpenPathCompensated_tvDist_le_of_region hq hq' hr hr' hW hR hR' hGap hH hLip hI
    (measurableSet_openPathIncrementBall n _) (Subset.rfl)
    (by unfold d; positivity) ?_ (hOut n _)
  intro x hx
  let y (i : Fin (n + 1)) := (Real.sqrt W)⁻¹ * x i
  have hy : ∀ i, |y i| ≤ R :=
    scaled_coords_abs_le_of_mem_cube hWp (openPathIncrementBall_subset_cube hR₀ hx)
  have hY := sum_sq_scaled_le_of_mem_ball hWp hx
  have hE := (hCubic q r R ⟨hq, hq₁⟩ ⟨hr, hr₁⟩ hR hR' y hy).trans
    ((mul_le_mul_of_nonneg_left hY (mul_nonneg hA.le hR)).trans_eq (by ring : A * R * R ^ 2 = A * R ^ 3))
  have hd : W * (A * R ^ 3) + L * (M * R) = d := by unfold d; ring
  rw [← hd]
  exact abs_scaledOpenPathCompensatedDensity_sub_gaussian_le hWp hL hLip x hE (sum_abs_le_card_mul_of_abs_le hy)

end NHBandPoisson
