module

public import NHBandPoisson.OpenKernelNearTwoFifthsLogSquaredWidthTail
public import NHBandPoisson.OpenKernelNearTwoFifthsTwoThirdsEndpointTail

/-! Each fixed exponential of the endpoint sum has negligible exterior
mass at the logarithmic cutoff. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_endpointExp_tail_of_logSquaredWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) ^ 2 /
      ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := openPathLogCubeCutoff (W n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    let p (n : ℕ) := ((m n + 1 : ℕ) : ℝ) / W n
    let f (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
      scaledOpenKernelHomogeneousDensity (w n) (z n) x * Real.exp (t * scaledOpenPathEndpoint (W n) x)
    (∀ᶠ n in atTop, Integrable (f n)) ∧
      Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n))ᶜ,
        openKernelLogSquaredWidthCenter (m n) (w n) (z n) * f n x) / Z n / p n) atTop (𝓝 0) := by
  intro W T Z p f
  let P (n : ℕ) (x : Fin (m n + 1) → ℝ) := t * scaledOpenPathEndpoint (W n) x
  let V (n : ℕ) := openPathLogOuterCutoff (W n)
  let c (n : ℕ) := openKernelLogSquaredWidthCenter (m n) (w n) (z n)
  let A (n : ℕ) := openPathIncrementCube (m n) (T n)
  let U (n : ℕ) := openPathIncrementCube (m n) (V n)
  let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := scaledOpenKernelHomogeneousDensity (w n) (z n) x *
    Real.exp (|t| * ((Real.sqrt (W n))⁻¹ * ∑ i, |x i|))
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (zero_lt_one.trans_le (hW n))
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  obtain ⟨_, hp₀, _, _⟩ := logSquaredWidth_cutoff_rates m W hW hWidth hScale
  have hTV (n : ℕ) : T n ≤ V n := openPathLogCubeCutoff_le_outerCutoff (W n)
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight (2 / 5) _) (integrable_openPathFlatGaussianWeight
      (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) _) (fun _ ↦ Real.exp_pos _)
  have hP (n : ℕ) : Measurable (P n) := by unfold P scaledOpenPathEndpoint; fun_prop
  have hLe (n : ℕ) (x : Fin (m n + 1) → ℝ) : f n x ≤ F n x :=
    mul_le_mul_of_nonneg_left (exp_scaledOpenPathEndpoint_le_exp_absSum (W n) t x)
      (scaledOpenKernelHomogeneousDensity_pos _ _ _).le
  have hf₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ f n x :=
    mul_nonneg (scaledOpenKernelHomogeneousDensity_pos _ _ _).le (Real.exp_pos _).le
  have hc (n : ℕ) : 0 ≤ c n := (Real.exp_pos _).le
  obtain ⟨hFI, hFar⟩ :=
    integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_far_tail_of_logSquaredWidth
      m w hw z hScale hB hRadius |t| (abs_nonneg _)
  have hfI : ∀ᶠ n in atTop, Integrable (f n) := by
    filter_upwards [hFI] with n hn
    have hfM : Measurable (f n) := (measurable_scaledOpenKernelHomogeneousDensity _ _).mul ((hP n).exp)
    refine hn.mono' hfM.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hf₀ n x)]
    exact hLe n x
  refine ⟨hfI, ?_⟩
  have hFar' : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, c n * f n x) / Z n / p n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (div_nonneg
      (integral_nonneg fun x ↦ mul_nonneg (hc n) (hf₀ n x)) (hZ n).le) (hp n).le) ?_ hFar
    filter_upwards [hfI, hFI] with n hFn hUn
    have hU := measurableSet_openPathIncrementCube (m n) (V n)
    have h := setIntegral_mono_on (hFn.const_mul (c n)).integrableOn (hUn.const_mul (c n)).integrableOn
      hU.compl fun x _ ↦ mul_le_mul_of_nonneg_left (hLe n x) (hc n)
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h (hZ n).le) (hp n).le
  obtain ⟨hVI, J, hJ, hVM⟩ := exists_openKernelBoundaryTilt_endpointExp_four_le m w hm z hp₀ hB hRadius t
  have hMedium := tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_centered_exp_medium_tail_of_logSquaredWidth
    m w hw z hScale hB hRadius P hP hVI J hVM
  have hMedium' : Tendsto (fun n ↦ (∫ x in U n ∩ (A n)ᶜ, c n * f n x) / Z n / p n) atTop (𝓝 0) := by
    simpa only [f, P, mul_assoc] using hMedium
  have h := hMedium'.add hFar'
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hfI] with n hFn
  have hU := measurableSet_openPathIncrementCube (m n) (V n)
  have hSub : A n ⊆ U n := fun x hx ↦
    mem_openPathIncrementCube.mpr fun i ↦ (mem_openPathIncrementCube.mp hx i).trans (hTV n)
  change ((∫ x in U n ∩ (A n)ᶜ, c n * f n x) / Z n / p n) + (∫ x in (U n)ᶜ, c n * f n x) / Z n / p n =
    (∫ x in (A n)ᶜ, c n * f n x) / Z n / p n
  have hI := hFn.const_mul (c n)
  rw [← integral_add_compl (μ := volume.restrict (A n)ᶜ) hU hI.integrableOn,
    Measure.restrict_restrict hU, Measure.restrict_restrict hU.compl,
    inter_eq_left.mpr (compl_subset_compl.mpr hSub), add_div, add_div]

end NHBandPoisson
