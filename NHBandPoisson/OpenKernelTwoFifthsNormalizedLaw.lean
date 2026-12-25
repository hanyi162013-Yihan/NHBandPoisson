module

public import NHBandPoisson.OpenKernelTwoFifthsDensity
public import NHBandPoisson.NormalizedPositiveDensityPushforward

/-! Normalize the real density of the actual open kernel increment law. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem exists_openPinnedKernelIncrementLaw_eq_twoFifths {k n : ℕ} {z : ℂ} (hz : ‖z‖ ^ 2 = 2 / 5) :
    ∃ hI : Integrable (openKernelTwoFifthsDensity (n := n) k z),
      openPinnedKernelIncrementLaw (k + 1) (n + 1) z =
        normalizedPositiveDensityLaw volume (openKernelTwoFifthsDensity k z)
          (measurable_openKernelTwoFifthsDensity k hz) hI (openKernelTwoFifthsDensity_pos k z) := by
  let X := Fin (n + 1) → ℝ
  let P := openPinnedKernelIncrementLaw (k + 1) (n + 1) z
  let f := openKernelTwoFifthsDensity (n := n) k z
  let G := gaussianProjectiveChartConstant (Fintype.card (DeletedSite (pathKernelAnchor (k + 1) (n + 1))))
  let C := normalizedPathGammaConstant (k + 1) (n + 1) * ENNReal.ofReal (kernelReferenceConstant (k + 2) (n + 1) (‖z‖ ^ 2))
  let K := openKernelTwoFifthsDensityConstant k n z
  let D := C * ENNReal.ofReal K
  let Z := ∫⁻ x, ENNReal.ofReal (f x)
  have hG₀ : G ≠ 0 := gaussianProjectiveChartConstant_ne_zero _
  have hGTop : G ≠ ∞ := gaussianProjectiveChartConstant_ne_top _
  have hK : 0 < K := openKernelTwoFifthsDensityConstant_pos k n z
  have hF : Measurable f := measurable_openKernelTwoFifthsDensity k hz
  have hP (x : X) : 0 < f x := openKernelTwoFifthsDensity_pos k z x
  have hLin {g : X → ℝ≥0∞} (hg : Measurable g) :
      G * (∫⁻ x, g x ∂(P : Measure X)) = D * ∫⁻ x, ENNReal.ofReal (f x) * g x := by
    have h := lintegral_openPinnedKernelIncrementLaw (Nat.zero_lt_succ k) z hg
    change G * (∫⁻ x, g x ∂(P : Measure X)) =
      C * ∫⁻ x, kernelActualMixtureDensity (k + 1) (Nat.zero_lt_succ k) z x * g x at h
    have hM : Measurable (fun x ↦ ENNReal.ofReal (f x) * g x) := hF.ennreal_ofReal.mul hg
    have hPt (x : X) : kernelActualMixtureDensity (k + 1) (Nat.zero_lt_succ k) z x =
        ENNReal.ofReal K * ENNReal.ofReal (f x) := by
      rw [kernelActualMixtureDensity_eq_twoFifths k hz]
      change ENNReal.ofReal (K * f x) = _
      exact ENNReal.ofReal_mul hK.le
    simp_rw [hPt, mul_assoc] at h
    rw [lintegral_const_mul (ENNReal.ofReal K) hM, ← mul_assoc] at h
    exact h
  have hN : G = D * Z := by
    simpa only [lintegral_const, measure_univ, mul_one] using hLin (g := fun _ ↦ 1) measurable_const
  have hD₀ : D ≠ 0 := by
    intro h
    exact hG₀ (by rw [hN, h, zero_mul])
  have hZ₀ : Z ≠ 0 := by
    intro h
    exact hG₀ (by rw [hN, h, mul_zero])
  have hDTop : D ≠ ∞ := by
    intro h
    exact hGTop (by rw [hN, h, ENNReal.top_mul hZ₀])
  have hZTop : Z ≠ ∞ := by
    intro h
    exact hGTop (by rw [hN, h, ENNReal.mul_top hD₀])
  have hI : Integrable f := (integrable_toReal_of_lintegral_ne_top hF.ennreal_ofReal.aemeasurable hZTop).congr
    (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (hP x).le)
  refine ⟨hI, ProbabilityMeasure.toMeasure_injective ?_⟩
  let J := ∫ x, f x
  have hJ : 0 < J := integral_pos_of_measurable_pos volume hF hI hP
  have hE : Z = ENNReal.ofReal J := (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x ↦ (hP x).le)).symm
  ext S hS
  let g : X → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hS
  have hL := hLin hg
  have hgS (μ : Measure X) : (∫⁻ x, g x ∂μ) = μ S := lintegral_indicator_one hS
  have hDens : (∫⁻ x, ENNReal.ofReal (f x) * g x) = ∫⁻ x in S, ENNReal.ofReal (f x) := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ S
    · simp only [g, indicator_of_mem hx, mul_one]
    · simp only [g, indicator_of_notMem hx, mul_zero]
  rw [hgS, hDens, hN, mul_assoc, ENNReal.mul_right_inj hD₀ hDTop] at hL
  change (P : Measure X) S = (volume.withDensity (fun x ↦ ENNReal.ofReal (f x / J))) S
  rw [withDensity_apply _ hS]
  have hEq (x : X) : ENNReal.ofReal (f x / J) = Z⁻¹ * ENNReal.ofReal (f x) := by
    rw [hE, ← ENNReal.ofReal_inv_of_pos hJ, ← ENNReal.ofReal_mul (inv_nonneg.mpr hJ.le)]
    exact congrArg ENNReal.ofReal (div_eq_inv_mul _ _)
  simp_rw [hEq]
  rw [lintegral_const_mul _ hF.ennreal_ofReal, ← hL, ← mul_assoc, ENNReal.inv_mul_cancel hZ₀ hZTop, one_mul]

theorem map_normalizedPositiveDensityLaw_coord_smul {m : ℕ} {s : ℝ} (hs : 0 < s)
    {f g : (Fin m → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hFI : Integrable f) (hGI : Integrable g)
    (hFP : ∀ x, 0 < f x) (hGP : ∀ x, 0 < g x)
    (hEq : ∀ x, f x = g (fun i ↦ s * x i)) :
    (normalizedPositiveDensityLaw volume f hf hFI hFP).map (fun x i ↦ s * x i) =
      normalizedPositiveDensityLaw volume g hg hGI hGP := by
  let X := Fin m → ℝ
  let e : X ≃L[ℝ] X := (LinearEquiv.smulOfNeZero ℝ X s hs.ne').toContinuousLinearEquiv
  let M := (volume : Measure X).map e
  let _ : IsAddHaarMeasure M := e.isAddHaarMeasure_map volume
  let b : ℝ≥0 := addHaarScalarFactor M (volume : Measure X)
  have hb : 0 < b := addHaarScalarFactor_pos_of_isAddHaarMeasure M (volume : Measure X)
  have hM : M = b • (volume : Measure X) := isAddLeftInvariant_eq_smul M volume
  have hMap : (volume : Measure X).map e = ENNReal.ofReal (b : ℝ) • volume := by
    rw [ENNReal.ofReal_coe_nnreal]
    exact hM
  exact map_normalizedPositiveDensityLaw_of_scaled_measure volume volume e e.continuous.measurable
    zero_lt_one (by exact_mod_cast hb) hMap hf hg hFI hGI hFP hGP (fun x ↦ by rw [one_mul]; exact hEq x)

end NHBandPoisson
