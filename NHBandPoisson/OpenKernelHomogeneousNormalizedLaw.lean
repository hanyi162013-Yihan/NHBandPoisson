module

public import NHBandPoisson.OpenKernelHomogeneousDensity
public import NHBandPoisson.OpenKernelTwoFifthsNormalizedLaw

/-! Normalize the real density of the actual open kernel increment law. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem exists_openPinnedKernelIncrementLaw_eq_homogeneous {k n : ℕ} (z : ℂ) :
    ∃ hI : Integrable (openKernelHomogeneousDensity (n := n) k z),
      openPinnedKernelIncrementLaw (k + 1) (n + 1) z =
        normalizedPositiveDensityLaw volume (openKernelHomogeneousDensity k z)
          (measurable_openKernelHomogeneousDensity k z) hI (openKernelHomogeneousDensity_pos k z) := by
  let X := Fin (n + 1) → ℝ
  let P := openPinnedKernelIncrementLaw (k + 1) (n + 1) z
  let f := openKernelHomogeneousDensity (n := n) k z
  let G := gaussianProjectiveChartConstant (Fintype.card (DeletedSite (pathKernelAnchor (k + 1) (n + 1))))
  let C := normalizedPathGammaConstant (k + 1) (n + 1) * ENNReal.ofReal (kernelReferenceConstant (k + 2) (n + 1) (‖z‖ ^ 2))
  let K := openKernelHomogeneousDensityConstant k n z
  let D := C * ENNReal.ofReal K
  let Z := ∫⁻ x, ENNReal.ofReal (f x)
  have hG₀ : G ≠ 0 := gaussianProjectiveChartConstant_ne_zero _
  have hGTop : G ≠ ∞ := gaussianProjectiveChartConstant_ne_top _
  have hK : 0 < K := openKernelHomogeneousDensityConstant_pos k n z
  have hF : Measurable f := measurable_openKernelHomogeneousDensity k z
  have hP (x : X) : 0 < f x := openKernelHomogeneousDensity_pos k z x
  have hLin {g : X → ℝ≥0∞} (hg : Measurable g) :
      G * (∫⁻ x, g x ∂(P : Measure X)) = D * ∫⁻ x, ENNReal.ofReal (f x) * g x := by
    have h := lintegral_openPinnedKernelIncrementLaw (Nat.zero_lt_succ k) z hg
    change G * (∫⁻ x, g x ∂(P : Measure X)) =
      C * ∫⁻ x, kernelActualMixtureDensity (k + 1) (Nat.zero_lt_succ k) z x * g x at h
    have hM : Measurable (fun x ↦ ENNReal.ofReal (f x) * g x) := hF.ennreal_ofReal.mul hg
    have hPt (x : X) : kernelActualMixtureDensity (k + 1) (Nat.zero_lt_succ k) z x =
        ENNReal.ofReal K * ENNReal.ofReal (f x) := by
      rw [kernelActualMixtureDensity_eq_homogeneous k z]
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

def scaledOpenKernelHomogeneousDensity {n : ℕ} (k : ℕ) (z : ℂ) (x : Fin (n + 1) → ℝ) : ℝ :=
  openKernelHomogeneousDensity k z (fun i ↦ (Real.sqrt ((k + 2 : ℕ) : ℝ))⁻¹ * x i)

theorem scaledOpenKernelHomogeneousDensity_pos {n : ℕ} (k : ℕ) (z : ℂ) (x : Fin (n + 1) → ℝ) :
    0 < scaledOpenKernelHomogeneousDensity k z x := openKernelHomogeneousDensity_pos k z _

theorem measurable_scaledOpenKernelHomogeneousDensity {n : ℕ} (k : ℕ) (z : ℂ) :
    Measurable (scaledOpenKernelHomogeneousDensity (n := n) k z) :=
  (measurable_openKernelHomogeneousDensity k z).comp (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).const_mul _)

theorem integrable_scaledOpenKernelHomogeneousDensity {n : ℕ} (k : ℕ) (z : ℂ) :
    Integrable (scaledOpenKernelHomogeneousDensity (n := n) k z) := by
  obtain ⟨hI, _⟩ := exists_openPinnedKernelIncrementLaw_eq_homogeneous (k := k) (n := n) z
  have hS : 0 < Real.sqrt ((k + 2 : ℕ) : ℝ) := by positivity
  exact hI.comp_smul (inv_ne_zero hS.ne')

theorem openPinnedKernelIncrementLaw_map_sqrtWidth_eq_homogeneous {k n : ℕ} (z : ℂ) :
    (openPinnedKernelIncrementLaw (k + 1) (n + 1) z).map
      (fun x i ↦ Real.sqrt ((k + 2 : ℕ) : ℝ) * x i) =
    normalizedPositiveDensityLaw volume (scaledOpenKernelHomogeneousDensity k z)
      (measurable_scaledOpenKernelHomogeneousDensity k z) (integrable_scaledOpenKernelHomogeneousDensity k z)
      (scaledOpenKernelHomogeneousDensity_pos k z) := by
  obtain ⟨hI, h⟩ := exists_openPinnedKernelIncrementLaw_eq_homogeneous (k := k) (n := n) z
  let s := Real.sqrt ((k + 2 : ℕ) : ℝ)
  have hs : 0 < s := by unfold s; positivity
  rw [h]
  apply map_normalizedPositiveDensityLaw_coord_smul hs
  intro x
  unfold scaledOpenKernelHomogeneousDensity
  congr 1
  funext i
  change x i = s⁻¹ * (s * x i)
  rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

end NHBandPoisson
