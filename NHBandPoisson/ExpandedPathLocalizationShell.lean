module

public import NHBandPoisson.ExpandedPathLocalizationSplit
public import NHBandPoisson.ExpandedPathLocalizationGeometry

/-! Expected threshold mass at one distance scale. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem threshold_coefficient_le (a : ℝ) (ha : 0 < a) :
    (ENNReal.ofReal (Real.sqrt (Real.pi / ((4200 * a) / 2))))⁻¹ ≤
      ENNReal.ofReal (100 * Real.sqrt a) := by
  have hpos : 0 < Real.pi / ((4200 * a) / 2) := by positivity
  rw [← ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 hpos), ← Real.sqrt_inv, inv_div]
  apply ENNReal.ofReal_le_ofReal
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt ha.le]
  apply (div_le_iff₀ Real.pi_pos).mpr
  have hpi : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  nlinarith [mul_nonneg (sub_nonneg.mpr hpi) ha.le]

/-- The conditional expected threshold mass at distances in `[4r,8r)`
is bounded uniformly at each prescribed bulk point. -/
theorem lintegral_openPinnedLogProfile_shell_le (m n : ℕ)
    (z : ℂ) (hz : ‖z‖ ≤ 1) {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (profileThresholdMass x (openProfileShell r) u) ∂openPinnedLogProfileLaw m n z) ≤
      ENNReal.ofReal (2500 * Real.sqrt (((m + 1 : ℕ) : ℝ) / (r : ℝ)) * Real.log (1 / u)) := by
  have hl : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((one_le_div hu).mpr hu')
  let ν := openPinnedLogProfileLaw m n z
  let : IsProbabilityMeasure ν := isProbabilityMeasure_openPinnedLogProfileLaw m n z
  let a : ℝ := ((m + 1 : ℕ) : ℝ) / (r : ℝ)
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast hr
  have ha : 0 < a := by dsimp [a]; positivity
  by_cases hsmall : r < n+n+2
  · let e := openCutoffEmbedding n
    let A (c : OpenCutoffCircle n) := openCutoffPreimage (cyclicBlockBall c r)
    let B (c : OpenCutoffCircle n) := openCutoffPreimage (cyclicCutoffBand c r)
    let H (c : OpenCutoffCircle n) := openCutoffPreimage (cyclicBlockBall c (12*r))
    let h (c : OpenCutoffCircle n) := cyclicProfileCutoff c r ∘ e
    let M (c : OpenCutoffCircle n) (x : Fin n → ℝ) :=
      thresholdShare u (normalizedProfileShare x (A c)) (normalizedProfileShare x (B c))
    let S (c : OpenCutoffCircle n) (x : Fin n → ℝ) := normalizedProfileShare x (H c)
    have hM (c : OpenCutoffCircle n) :
        (∫⁻ x, ENNReal.ofReal (M c x) ∂ν) ≤
          ENNReal.ofReal (100 * Real.sqrt a * Real.log (1 / u)) * ∫⁻ x, ENNReal.ofReal (S c x) ∂ν := by
      have hA : A c ⊆ H c := by
        intro i hi
        have hd := mem_cyclicBlockBall.mp (mem_openCutoffPreimage.mp hi)
        exact mem_openCutoffPreimage.mpr (mem_cyclicBlockBall.mpr (by omega))
      have hB : B c ⊆ H c := by
        intro i hi
        have hd := ((Finset.mem_filter.mp (mem_openCutoffPreimage.mp hi)).2).2
        exact mem_openCutoffPreimage.mpr (mem_cyclicBlockBall.mpr (by omega))
      have hAB : Disjoint (A c) (B c) := by
        apply Finset.disjoint_left.mpr
        intro i hi hj
        have ha := mem_cyclicBlockBall.mp (mem_openCutoffPreimage.mp hi)
        have hb := ((Finset.mem_filter.mp (mem_openCutoffPreimage.mp hj)).2).1
        omega
      have hE : (84 * ((m + 1 : ℕ) : ℝ)) * ∑ i : Fin n, (h c i.succ - h c i.castSucc) ^ 2 ≤ 4200 * a := by
        have he := (openCutoffEnergy_le (cyclicProfileCutoff c r)).trans (cyclicProfileCutoff_energy_le c hr)
        calc
          _ ≤ (84 * ((m + 1 : ℕ) : ℝ)) * (50 / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left he (by positivity)
          _ = _ := by dsimp [a]; ring
      have h₀ (i : Fin (n+1)) (hi : i∈A c) : h c i=0 :=
        cyclicProfileCutoff_zero_inner c hr _ (mem_openCutoffPreimage.mp hi)
      have h₁ (i : Fin (n+1)) (hi : i∈B c) : h c i=1 :=
        cyclicProfileCutoff_one_band c hr _ (mem_openCutoffPreimage.mp hi)
      have hC (i : Fin (n+1)) (hi : i∈(H c)ᶜ) : h c i=0 :=
        cyclicProfileCutoff_zero_outside c hr _ (Finset.mem_compl.mpr
          (fun ht ↦ Finset.mem_compl.mp hi (mem_openCutoffPreimage.mpr ht)))
      rw [ENNReal.ofReal_mul (show 0 ≤ 100 * Real.sqrt a by positivity), mul_assoc]
      exact (openPinnedLogProfileLaw_threshold_splitting hu m z hz (h c)
        (A c) (B c) (H c) hA hB hAB h₀ h₁ hC
        (show 0 < 4200 * a by positivity) hE).trans
          (mul_le_mul_of_nonneg_right (threshold_coefficient_le a ha) zero_le)
    have hMm (c : OpenCutoffCircle n) : Measurable (fun x ↦ ENNReal.ofReal (M c x)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_thresholdShare u (continuous_normalizedProfileShare (A c)).measurable
          (continuous_normalizedProfileShare (B c)).measurable)
    have hSm (c : OpenCutoffCircle n) : Measurable (fun x ↦ ENNReal.ofReal (S c x)) :=
      ENNReal.measurable_ofReal.comp (continuous_normalizedProfileShare (H c)).measurable
    have hAnn := ENNReal.measurable_ofReal.comp (measurable_profileThresholdMass (n := n) (openProfileShell r) u)
    have hSumS : (∑ c, ∫⁻ x, ENNReal.ofReal (S c x) ∂ν) ≤ ENNReal.ofReal (24 * (r : ℝ) + 1) := by
      rw [← lintegral_finsetSum _ (fun c _ ↦ hSm c)]
      calc
        _ ≤ ∫⁻ _x, ENNReal.ofReal (24 * (r : ℝ) + 1) ∂ν := by
          apply lintegral_mono
          intro x
          dsimp only
          rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ normalizedProfileShare_nonneg x (H c))]
          exact ENNReal.ofReal_le_ofReal (sum_openSupport_profileShare_le x r)
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    have hmul : ENNReal.ofReal ((r : ℝ) + 1) * (∫⁻ x, ENNReal.ofReal (profileThresholdMass x (openProfileShell r) u) ∂ν) ≤
        ENNReal.ofReal ((r : ℝ) + 1) * ENNReal.ofReal (2500 * Real.sqrt a * Real.log (1 / u)) := by
      calc
        _ = ∫⁻ x, ENNReal.ofReal ((r : ℝ) + 1) * ENNReal.ofReal (profileThresholdMass x (openProfileShell r) u) ∂ν :=
          (lintegral_const_mul _ hAnn).symm
        _ ≤ ∫⁻ x, ∑ c, ENNReal.ofReal (M c x) ∂ν := by
          apply lintegral_mono
          intro x
          dsimp only
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sum_of_nonneg
            (fun c _ ↦ thresholdShare_nonneg u (normalizedProfileShare x (B c)) (normalizedProfileShare_nonneg x (A c)))]
          exact ENNReal.ofReal_le_ofReal (openProfileThresholdMass_shell_cover x hsmall u)
        _ = ∑ c, ∫⁻ x, ENNReal.ofReal (M c x) ∂ν := lintegral_finsetSum _ (fun c _ ↦ hMm c)
        _ ≤ ∑ c, ENNReal.ofReal (100 * Real.sqrt a * Real.log (1 / u)) * ∫⁻ x, ENNReal.ofReal (S c x) ∂ν :=
          Finset.sum_le_sum fun c _ ↦ hM c
        _ ≤ ENNReal.ofReal (100 * Real.sqrt a * Real.log (1 / u)) * ENNReal.ofReal (24 * (r : ℝ) + 1) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hSumS zero_le
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          nlinarith only [mul_nonneg (Real.sqrt_nonneg a) hl,
            mul_nonneg (mul_nonneg (Real.sqrt_nonneg a) hl) hr₀.le]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (show 0 < (r : ℝ) + 1 by positivity)).ne'
      ENNReal.ofReal_ne_top).mp hmul
  · have hE (i : Fin (n + 1)) : openProfileShell r i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have h := ((Finset.mem_filter.mp hj).2).1
      unfold openBlockDistance at h
      omega
    simp [profileThresholdMass_empty _ _ hu hE]

end NHBandPoisson
