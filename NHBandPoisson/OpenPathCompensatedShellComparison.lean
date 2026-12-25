module

public import NHBandPoisson.OpenPathCompensatedShellTail

/-! A quantitative total-variation bound with Gaussian shell estimates. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

theorem exists_scaledOpenPathCompensated_densityIntegrals_le_shells {q r L : ℝ}
    (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L) :
    ∃ K > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧
      ∀ {n : ℕ} {W R : ℝ} (hW : 1 ≤ W) (_hR : 0 < R) (_hRρ : R ≤ ρ)
        (_hRad : 1 ≤ Real.sqrt W * R)
        (_hPadding : 2 * K * ((n + 1 : ℕ) : ℝ) ≤ (2 * (1 - q) / 9) * W * R / 8)
        (hGap : L ≤ (openPathCoercivityConstant q / 4) * Real.sqrt W)
        (H : (Fin (n + 1) → ℝ) → ℝ) (hH : Measurable H)
        (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|),
        let hGap' : L ≤ (openPathCoercivityConstant q / 2) * Real.sqrt W :=
          hGap.trans (mul_le_mul_of_nonneg_right
            (by linarith only [(openPathCoercivityConstant_pos hq').le]) (Real.sqrt_nonneg _))
        let _hI := integrable_scaledOpenPathCompensatedDensity hq hq' hr hr' hW hGap' hH hLip
        let M : ℝ := (n + 1 : ℕ)
        let e := Real.exp (-((2 * (1 - q) / 9) * W * R ^ 2 / 8))
        let Z := ∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x
        (∫ x : Fin (n + 1) → ℝ, |scaledOpenPathCompensatedDensity q r W H x - openPathFlatGaussianWeight q x|) ≤
          ((Real.exp (K * M * R) - 1) + 2 * M * e / (1 - e) + 2 * M * e +
            Real.exp (B * M - (openPathCoercivityConstant q / 2) * W * ρ ^ 2)) * Z ∧
        (∫ x in (openPathIncrementCube n (Real.sqrt W * R))ᶜ, scaledOpenPathCompensatedDensity q r W H x) ≤
          (2 * M * e / (1 - e) + Real.exp (B * M - (openPathCoercivityConstant q / 2) * W * ρ ^ 2)) * Z := by
  obtain ⟨A, hA, hCubic⟩ := exists_openPathCompensatedEnergy_cubic_error_sumSquares
  obtain ⟨B, hB, hOut⟩ := exists_integral_openPathOuterLaplaceEnvelope_div_le hq hq'
  let a := 2 * (1 - q) / 9
  let β := (2 * A + L) / a
  let K := openPathLocalGaussianLoss q A L
  let ρ := 1 / (2 * (β + 1))
  have hq₁ : q < 1 := by linarith only [hq']
  have hr₁ : r ≤ 1 := by linarith only [hr']
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq₁]
  have hβ : 0 < β := by unfold β; positivity
  have hK : 0 < K := by
    change 0 < β + L / 2
    exact add_pos_of_pos_of_nonneg hβ (by positivity)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ₁ : ρ ≤ 1 := by
    unfold ρ
    exact (div_le_one (by positivity)).mpr (by linarith only [hβ])
  have hρB : openPathLocalPrecisionDecrease q A L ρ ≤ 1 / 2 := by
    change β * ρ ≤ 1 / 2
    unfold ρ
    rw [← mul_div_assoc, mul_one]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hβ])
  refine ⟨K, hK, B, hB, ρ, hρ, hρ₁, ?_⟩
  intro n W R hW hR hRρ hRad hPadding hGap H hH hLip hGap' hI M e
  let C := openPathCoercivityConstant q
  let U := openPathIncrementCube n (Real.sqrt W * R)
  let V := openPathIncrementCube n (Real.sqrt W * ρ)
  let f := scaledOpenPathCompensatedDensity q r W H
  let g := openPathFlatGaussianWeight (n := n) q
  let Z := ∫ x, g x
  have hWp := zero_lt_one.trans_le hW
  have hS := Real.sqrt_nonneg W
  have hU : MeasurableSet U := measurableSet_openPathIncrementCube n _
  have hV : MeasurableSet V := measurableSet_openPathIncrementCube n _
  have hg := measurable_openPathFlatGaussianWeight q n
  have hgI := integrable_openPathFlatGaussianWeight hq hq₁ n
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume hg hgI (fun _ ↦ Real.exp_pos _)
  have hAbs : Integrable (fun x ↦ |f x - g x|) := (hI.sub hgI).abs
  have hCubic' (T : ℝ) (hT : T ∈ Icc 0 ρ) :=
    hCubic q r T ⟨hq, hq₁.le⟩ ⟨hr, hr₁⟩ hT.1 (hT.2.trans hρ₁) (n := n)
  have hBR : openPathLocalPrecisionDecrease q A L R ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hRρ hβ.le : β * R ≤ β * ρ).trans hρB
  have hIn : (∫ x in U, |f x - g x|) ≤ (Real.exp (K * M * R) - 1) * Z :=
    setIntegral_abs_scaledOpenPathCompensatedDensity_sub_gaussian_cube_le hq hq₁ hWp hL hA.le
      hR.le hRad hI hLip (hCubic' R ⟨hR.le, hRρ⟩) hBR
  have hMid : (∫ x in V ∩ Uᶜ, f x) ≤ (2 * M * e / (1 - e)) * Z :=
    setIntegral_scaledOpenPathCompensatedDensity_between_cubes_le hq hq₁ hWp hL hA.le hR hRρ
      hRad hI hLip hCubic' hρB hPadding
  have hTail : (∫ x in Vᶜ, f x) ≤ Real.exp (B * M - (C / 2) * W * ρ ^ 2) * Z := by
    let D := openPathOuterLaplaceEnvelope (n := n) C (Real.sqrt W * ρ)
    have hB := hOut n (Real.sqrt W * ρ)
    have hB' : (∫ x, D x) / Z ≤ Real.exp (B * M - (C / 2) * W * ρ ^ 2) := by
      have hEq : (Real.sqrt W * ρ) ^ 2 = W * ρ ^ 2 := by rw [mul_pow, Real.sq_sqrt hWp.le]
      exact hB.2.trans_eq (by simp only [hEq, C, M, mul_assoc])
    calc
      _ ≤ ∫ x in Vᶜ, D x := setIntegral_mono_on hI.integrableOn hB.1.integrableOn hV.compl
        (fun _ hx ↦ scaledOpenPathCompensatedDensity_le_outerEnvelope hq hq' hr hr' hW hGap
          (mul_nonneg hS hρ.le) (mul_le_of_le_one_right hS hρ₁) hLip hx)
      _ ≤ ∫ x, D x := setIntegral_le_integral hB.1 (ae_of_all _ (fun _ ↦ by unfold D openPathOuterLaplaceEnvelope; positivity))
      _ ≤ _ := (div_le_iff₀ hZ).mp hB'
  have hFout : (∫ x in Uᶜ, f x) ≤
      (2 * M * e / (1 - e)) * Z + Real.exp (B * M - (C / 2) * W * ρ ^ 2) * Z := by
    have hUV : U ⊆ V := fun x hx ↦ mem_openPathIncrementCube.mpr fun i ↦
      (mem_openPathIncrementCube.mp hx i).trans (mul_le_mul_of_nonneg_left hRρ hS)
    have hSet : Uᶜ \ V = Vᶜ := by
      ext x
      constructor
      · exact fun h ↦ h.2
      · exact fun h ↦ ⟨fun hx ↦ h (hUV hx), h⟩
    have hSplit := integral_inter_add_sdiff (s := Uᶜ) hV hI.integrableOn
    change (∫ x in Uᶜ ∩ V, f x) + (∫ x in Uᶜ \ V, f x) = _ at hSplit
    rw [hSet, inter_comm] at hSplit
    exact hSplit.symm.le.trans (add_le_add hMid hTail)
  have hGout : (∫ x in Uᶜ, g x) ≤ (2 * M * e) * Z := by
    have h := setIntegral_openPathWidenedGaussianWeight_cube_compl_le hq hq₁
      (b := 0) le_rfl (by norm_num) (mul_nonneg hS hR.le) n
    simp only [openPathWidenedGaussianWeight, sub_zero, Real.sqrt_one, one_smul, zero_mul,
      zero_sub, mul_pow, Real.sq_sqrt hWp.le] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) hZ.le)
    change -(a * (W * R ^ 2) / 4) ≤ -(a * W * R ^ 2 / 8)
    have h₀ : 0 ≤ a * W * R ^ 2 := by positivity
    linarith only [h₀]
  have hInt : (∫ x, |f x - g x|) ≤
      ((Real.exp (K * M * R) - 1) + 2 * M * e / (1 - e) + 2 * M * e +
        Real.exp (B * M - (C / 2) * W * ρ ^ 2)) * Z := by
    rw [← integral_add_compl hU hAbs]
    have hSInt : (∫ x in Uᶜ, |f x - g x|) ≤ (∫ x in Uᶜ, f x) + ∫ x in Uᶜ, g x := by
      rw [← integral_add hI.integrableOn hgI.integrableOn]
      exact integral_mono hAbs.integrableOn (hI.add hgI).integrableOn fun x ↦
        (abs_sub _ _).trans_eq (by rw [abs_of_pos (show 0 < f x from Real.exp_pos _),
          abs_of_pos (show 0 < g x from Real.exp_pos _)])
    have he := add_le_add hIn (hSInt.trans (add_le_add hFout hGout))
    exact he.trans_eq (by ring)
  intro Z'
  exact ⟨hInt, hFout.trans_eq (by rw [add_mul])⟩

theorem exists_scaledOpenPathCompensated_tvDist_le_shells {q r L : ℝ}
    (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L) :
    ∃ K > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧
      ∀ {n : ℕ} {W R : ℝ} (hW : 1 ≤ W) (_hR : 0 < R) (_hRρ : R ≤ ρ)
        (_hRad : 1 ≤ Real.sqrt W * R)
        (_hPadding : 2 * K * ((n + 1 : ℕ) : ℝ) ≤ (2 * (1 - q) / 9) * W * R / 8)
        (hGap : L ≤ (openPathCoercivityConstant q / 4) * Real.sqrt W)
        (H : (Fin (n + 1) → ℝ) → ℝ) (hH : Measurable H)
        (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|),
        let hGap' : L ≤ (openPathCoercivityConstant q / 2) * Real.sqrt W :=
          hGap.trans (mul_le_mul_of_nonneg_right
            (by linarith only [(openPathCoercivityConstant_pos hq').le]) (Real.sqrt_nonneg _))
        let hI := integrable_scaledOpenPathCompensatedDensity hq hq' hr hr' hW hGap' hH hLip
        let M : ℝ := (n + 1 : ℕ)
        let e := Real.exp (-((2 * (1 - q) / 9) * W * R ^ 2 / 8))
        tvDist (scaledOpenPathCompensatedProbabilityLaw q r W H hH hI : Measure (Fin (n + 1) → ℝ))
          ((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)) ≤
          2 * ((Real.exp (K * M * R) - 1) + 2 * M * e / (1 - e) + 2 * M * e +
            Real.exp (B * M - (openPathCoercivityConstant q / 2) * W * ρ ^ 2)) := by
  obtain ⟨K, hK, B, hB, ρ, hρ, hρ₁, hRaw⟩ :=
    exists_scaledOpenPathCompensated_densityIntegrals_le_shells hq hq' hr hr' hL
  refine ⟨K, hK, B, hB, ρ, hρ, hρ₁, ?_⟩
  intro n W R hW hR hRρ hRad hPadding hGap H hH hLip hGap' hI M e
  let g := openPathFlatGaussianWeight (n := n) q
  let Z := ∫ x, g x
  have hq₁ : q < 1 := by linarith only [hq']
  have hg := measurable_openPathFlatGaussianWeight q n
  have hgI := integrable_openPathFlatGaussianWeight hq hq₁ n
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume hg hgI (fun _ ↦ Real.exp_pos _)
  have hInt := (hRaw hW hR hRρ hRad hPadding hGap H hH hLip).1
  rw [openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq₁ n hgI]
  have hTV := tvDist_normalizedPositiveDensityLaw_le volume
    (measurable_scaledOpenPathCompensatedDensity q r W hH) hg hI hgI (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _)
  exact hTV.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInt (by norm_num)) hZ.le).trans_eq
    (by
      let A := (Real.exp (K * M * R) - 1) + 2 * M * e / (1 - e) + 2 * M * e +
        Real.exp (B * M - (openPathCoercivityConstant q / 2) * W * ρ ^ 2)
      change 2 * (A * Z) / Z = 2 * A
      rw [← mul_assoc, mul_div_cancel_right₀ _ hZ.ne']))

end NHBandPoisson
