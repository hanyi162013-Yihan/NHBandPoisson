module

public import NHBandPoisson.OpenKernelNearTwoFifthsBoundaryCutoff
public import NHBandPoisson.OpenPathFlatLinearTiltedDensity
public import NHBandPoisson.OpenPathTiltedBoundaryWeight
public import NHBandPoisson.NormalizedPositiveDensityTestIntegrable
public import NHBandPoisson.OpenPathTranslatedCubeTail
public import NHBandPoisson.WeightedDensityTranslationExpansion
public import NHBandPoisson.OpenKernelTwoFifthsEndpointWide

/-! The signed endpoint deficit follows from the local density translation
once the weighted tails and the averaged boundary error are controlled. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem tendsto_scaledOpenPinnedKernel_endpointExpDeficit_of_centeredTranslation
    (m w : ℕ → ℕ) (z : ℕ → ℂ) (T c : ℕ → ℝ) (t : ℝ)
    (hT : ∀ n, 0 ≤ T n) (hc : ∀ n, 0 < c n)
    (hp₀ : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hClose :
      let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
      Tendsto (fun n ↦ (∫ x, |c n * scaledOpenKernelHomogeneousDensity (w n) (z n) x -
        openPathFlatLinearTiltedWeight (2 / 5) (v n) x|) / Z n) atTop (𝓝 0))
    (hDT :
      let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
      Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n))ᶜ,
        c n * scaledOpenKernelHomogeneousDensity (w n) (z n) x) / Z n / p n) atTop (𝓝 0))
    (hWeighted :
      let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
      let f (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
        scaledOpenKernelHomogeneousDensity (w n) (z n) x * Real.exp (-t * scaledOpenPathEndpoint (W n) x)
      (∀ᶠ n in atTop, Integrable (f n)) ∧
        Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n))ᶜ,
          c n * f n x) / Z n / p n) atTop (𝓝 0))
    (hΦ :
      Tendsto (fun n ↦ (∫ x, openPathTiltedBoundaryWeight ((w n + 2 : ℕ) : ℝ) (2 * T n) (-t) x
        ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))))
        atTop (𝓝 0))
    (hExpansion :
      let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
      let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
      let f (n : ℕ) := scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
      let u (n : ℕ) := openKernelVaryingCovariantEndpointStep (m n) (W n) (‖z n‖ ^ 2) t
      let e (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
        Real.log (f n (x + u n)) - (Real.log (f n x) - t * scaledOpenPathEndpoint (W n) x) -
          (5 / 4) * (t - t ^ 2) * p n
      ∃ K ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (∀ i, |u n i| ≤ T n) ∧
        ∀ x ∈ openPathIncrementCube (m n) (2 * T n),
          |e n x| ≤ (ε + K * openPathBoundaryWeight (2 * T n) x) * p n ∧ |e n x| ≤ 1) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    (∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (-t * scaledOpenPathEndpoint (W n) x))
      (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) ∧
    Tendsto (fun n ↦ (1 - ∫ x, Real.exp (-t * scaledOpenPathEndpoint (W n) x)
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) /
        (((m n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 ((5 / 4) * (t - t ^ 2))) := by
  intro W
  let q : ℝ := 2 / 5
  have hq : 0 ≤ q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  let U (n : ℕ) := openPathIncrementCube (m n) (2 * T n)
  let U₀ (n : ℕ) := openPathIncrementCube (m n) (T n)
  let Φ (n : ℕ) := openPathBoundaryWeight (n := m n) (2 * T n)
  let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
  let u (n : ℕ) := openKernelVaryingCovariantEndpointStep (m n) (W n) (‖z n‖ ^ 2) t
  let f (n : ℕ) := scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
  let D (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * f n x
  let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := D n (x + u n)
  let S (n : ℕ) := scaledOpenPathEndpoint (n := m n) (W n)
  let A (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.exp (-t * S n x)
  let E (n : ℕ) (x : Fin (m n + 1) → ℝ) := D n x * A n x
  let G (n : ℕ) := openPathFlatLinearTiltedWeight q (v n)
  let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight q x
  let N (n : ℕ) := ∫ x, D n x
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  let P (n : ℕ) := scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)
  let ℓ := (5 / 4) * (t - t ^ 2)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hfI (n : ℕ) : Integrable (f n) := integrable_scaledOpenKernelHomogeneousDensity _ _
  have hfM (n : ℕ) : Measurable (f n) := measurable_scaledOpenKernelHomogeneousDensity _ _
  have hf₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < f n x := scaledOpenKernelHomogeneousDensity_pos _ _ _
  have hD₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < D n x := mul_pos (hc n) (hf₀ n x)
  have hDI (n : ℕ) : Integrable (D n) := (hfI n).const_mul _
  have hDM (n : ℕ) : Measurable (D n) := (hfM n).const_mul _
  have hAM (n : ℕ) : Measurable (A n) := by unfold A S scaledOpenPathEndpoint; fun_prop
  have hE₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < E n x := mul_pos (hD₀ n x) (Real.exp_pos _)
  have hN (n : ℕ) : 0 < N n := integral_pos_of_measurable_pos volume (hDM n) (hDI n) (hD₀ n)
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q _)
    (integrable_openPathFlatGaussianWeight hq hq' _) (fun _ ↦ Real.exp_pos _)
  have hG (n : ℕ) : Z n ≤ ∫ x, G n x := by
    rw [show (∫ x, G n x) = _ from (openPathFlatLinearTiltedWeight_integral_eq hq hq' (v n)).2]
    have h := (posDef_openPathFlatPrecision hq hq' (m n)).inv.posSemidef.dotProduct_mulVec_nonneg (v n)
    exact le_mul_of_one_le_right (hZ n).le
      (Real.one_le_exp (div_nonneg (by simpa only [star_trivial] using h) (by norm_num)))
  have hComp : ∀ᶠ n in atTop, Z n ≤ 2 * N n := by
    filter_upwards [hClose.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    have hL : (∫ x, G n x) - N n ≤ ∫ x, |D n x - G n x| := by
      have h := abs_integral_le_integral_abs (f := fun x ↦ D n x - G n x) (μ := volume)
      rw [integral_sub (hDI n) (integrable_openPathFlatLinearTiltedWeight hq hq' (v n)), abs_sub_comm] at h
      exact (le_abs_self _).trans h
    have h := (div_lt_iff₀ (hZ n)).mp hn
    linarith only [h, hL, hG n]
  have hTransfer (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
      (hA : Tendsto (fun n ↦ a n / Z n / p n) atTop (𝓝 0)) :
      Tendsto (fun n ↦ a n / N n / p n) atTop (𝓝 0) := by
    have h := hA.const_mul (2 : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (div_nonneg (ha n) (hN n).le) (hp n).le) ?_ h
    filter_upwards [hComp] with n hn
    have hL : a n / N n ≤ 2 * (a n / Z n) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (hN n) (hZ n)]
      exact (mul_le_mul_of_nonneg_left hn (ha n)).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right hL (hp n).le).trans_eq (by ring)
  obtain ⟨hWeightedI, hWeightedTail⟩ := hWeighted
  have hEI : ∀ᶠ n in atTop, Integrable (E n) := hWeightedI.mono fun n hn ↦ by
    simpa only [E, D, A, S, f, mul_assoc] using hn.const_mul (c n)
  have hP (n : ℕ) : (P n : Measure (Fin (m n + 1) → ℝ)) =
      (normalizedPositiveDensityLaw volume (D n) (hDM n) (hDI n) (hD₀ n) : Measure _) := by
    unfold P scaledOpenPinnedKernelIncrementLaw
    rw [openPinnedKernelIncrementLaw_map_sqrtWidth_eq_homogeneous,
      ← normalizedPositiveDensityLaw_const_mul volume (hfM n) (hfI n) (hf₀ n) (hc n)]
  refine ⟨hEI.mono fun n hn ↦ ?_, ?_⟩
  · rw [hP n]
    exact (integrable_normalizedPositiveDensityLaw_iff volume (hDM n) (hDI n) (hD₀ n) (A n)).mpr hn
  have hDT' := hTransfer (fun n ↦ ∫ x in (U₀ n)ᶜ, D n x) (fun n ↦ integral_nonneg fun x ↦ (hD₀ n x).le) hDT
  obtain ⟨K, hK, hErr⟩ := hExpansion
  have hFT : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, F n x) / N n / p n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (div_nonneg (integral_nonneg fun x ↦
      (hD₀ n (x + u n)).le) (hN n).le) (hp n).le) ?_ hDT'
    filter_upwards [hErr 1 zero_lt_one] with n hn
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (setIntegral_openPathIncrementCube_compl_translate_le (hDI n) (fun x ↦ (hD₀ n x).le) hn.1)
      (hN n).le) (hp n).le
  have hET : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, E n x) / N n / p n) atTop (𝓝 0) := by
    apply hTransfer _ (fun n ↦ integral_nonneg fun x ↦ (hE₀ n x).le)
    have hTail : Tendsto (fun n ↦ (∫ x in (U₀ n)ᶜ, E n x) / Z n / p n) atTop (𝓝 0) := by
      simpa only [U₀, E, D, A, S, f, mul_assoc] using hWeightedTail
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (div_nonneg (integral_nonneg fun x ↦
      (hE₀ n x).le) (hZ n).le) (hp n).le) ?_ hTail
    filter_upwards [hEI] with n hEn
    have hSub : (U n)ᶜ ⊆ (U₀ n)ᶜ := compl_subset_compl.mpr fun x hx ↦ mem_openPathIncrementCube.mpr fun i ↦
      (mem_openPathIncrementCube.mp hx i).trans (by linarith only [hT n])
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (setIntegral_mono_set hEn.integrableOn (ae_of_all _ fun x ↦ (hE₀ n x).le) hSub.eventuallyLE)
      (hZ n).le) (hp n).le
  have hΦ₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ Φ n x := openPathBoundaryWeight_nonneg _ _
  have hΦI : ∀ᶠ n in atTop, Integrable (fun x ↦ E n x * Φ n x) := by
    filter_upwards [hEI] with n hn
    refine (hn.mul_const ((2 * T n) ^ 2)).mono'
      (((hDM n).mul (hAM n)).mul (measurable_openPathBoundaryWeight _ _)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hE₀ n x).le (hΦ₀ n x))]
    exact mul_le_mul_of_nonneg_left (openPathBoundaryWeight_le (mul_nonneg (by norm_num) (hT n)) x) (hE₀ n x).le
  have hΦT : Tendsto (fun n ↦ (∫ x, E n x * Φ n x) / N n) atTop (𝓝 0) := by
    refine hΦ.congr fun n ↦ ?_
    change (∫ x, openPathTiltedBoundaryWeight (W n) (2 * T n) (-t) x
      ∂(P n : Measure (Fin (m n + 1) → ℝ))) = _
    rw [hP n, integral_normalizedPositiveDensityLaw_eq_div]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      change D n x * (Φ n x * A n x) = D n x * A n x * Φ n x
      ring
  have hShift (n : ℕ) : (∫ x, F n x) = N n := integral_add_right_eq_self (D n) (u n)
  have hMass : Tendsto (fun n ↦ (∫ x, F n x) / N n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ by rw [hShift, div_self (hN n).ne']
  have hFI : ∀ᶠ n in atTop, Integrable (F n) ∧ Integrable (E n) := hEI.mono fun n hn ↦
    ⟨(measurePreserving_add_right volume (u n)).integrable_comp_of_integrable (hDI n), hn⟩
  have hLocal (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x ∈ U n,
      |Real.log (F n x) - Real.log (E n x) - ℓ * p n| ≤ (ε + K * Φ n x) * p n ∧
        |Real.log (F n x) - Real.log (E n x) - ℓ * p n| ≤ 1 := by
    filter_upwards [hErr ε hε] with n hn x hx
    have he : Real.log (F n x) - Real.log (E n x) - ℓ * p n =
        Real.log (f n (x + u n)) - (Real.log (f n x) - t * S n x) - ℓ * p n := by
      change Real.log (c n * f n (x + u n)) - Real.log ((c n * f n x) * Real.exp (-t * S n x)) - ℓ * p n = _
      rw [Real.log_mul (hD₀ n x).ne' (Real.exp_ne_zero _), Real.log_exp,
        Real.log_mul (hc n).ne' (hf₀ n (x + u n)).ne', Real.log_mul (hc n).ne' (hf₀ n x).ne']
      ring
    rw [he]
    exact hn.2 x hx
  have hExp := tendsto_integral_density_sub_of_weightedLogExpansion (fun _ ↦ volume) F E U
    (fun _ ↦ measurableSet_openPathIncrementCube _ _) N p hN hp hp₀ (fun n x ↦ hD₀ n (x + u n))
    hE₀ hFI hMass hFT hET Φ hΦ₀ hΦI hΦT hK hLocal
  refine hExp.congr fun n ↦ ?_
  change ((∫ x, F n x) - ∫ x, E n x) / N n / p n =
    (1 - ∫ x, A n x ∂(P n : Measure _)) / p n
  rw [hShift, hP n, integral_normalizedPositiveDensityLaw_eq_div, sub_div, div_self (hN n).ne']

end NHBandPoisson
