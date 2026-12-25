module

public import NHBandPoisson.OpenKernelSmoothClippedLogRatio
public import NHBandPoisson.OpenPathSmoothClippedEnergyConcentration
public import NHBandPoisson.CenteredExponentialSparseComparison
public import NHBandPoisson.OpenPathGaussianSparseExponentialMoment
public import NHBandPoisson.OpenKernelNearTwoFifthsLogSquaredWidthTail
public import NHBandPoisson.OpenPathSublinearWidthCutoffs

/-! Centered exponential moments of the actual clipped density ratio
converge to one at every sublinear path length. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

private theorem eventually_one_le_integral_exp_centered_of_bounded
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (μ : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (μ n)] (F : (n : ℕ) → X n → ℝ)
    (hF : ∀ n, Measurable (F n)) (hB : ∀ᶠ n in atTop, ∃ C : ℝ, ∀ x, |F n x| ≤ C) (t : ℝ) :
    ∀ᶠ n in atTop, 1 ≤ ∫ x, Real.exp (t * (F n x - ∫ y, F n y ∂μ n)) ∂μ n := by
  filter_upwards [hB] with n hn
  let d := ∫ y, F n y ∂μ n
  have hI : Integrable (F n) (μ n) := integrable_of_measurable_abs_le (hF n) hn.choose_spec
  have hE : Integrable (fun x ↦ Real.exp (t * (F n x - d))) (μ n) := by
    refine integrable_exp_of_measurable_abs_le (((hF n).sub_const d).const_mul t)
      (M := |t| * (hn.choose + |d|)) fun x ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hn.choose_spec x) le_rfl)) (abs_nonneg _)
  exact one_le_integral_exp_centered hI hE

theorem tendsto_integral_exp_centered_openKernelClippedHomogeneousLogRatio_of_sublinearWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := openPathLogCubeCutoff (W n)
    let F (n : ℕ) := openKernelClippedHomogeneousLogRatio (n := m n) (w n) (z n) (T n)
    let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
    Tendsto (fun n ↦ ∫ x, Real.exp (t * (F n x - ∫ y, F n y ∂μ n)) ∂μ n) atTop (𝓝 1) := by
  intro W T F μ
  let r : ℝ := 2 / 5
  let s (n : ℕ) := Real.sqrt (W n)
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let X (n : ℕ) := Fin (m n + 1) → ℝ
  let E (n : ℕ) := EuclideanSpace ℝ (Fin (m n + 1))
  let ν (n : ℕ) := openPathFlatQuadraticIncrementLaw r 1 (m n)
  let e (n : ℕ) : X n ≃ᵐ E n := MeasurableEquiv.toLp 2 (X n)
  let A (n : ℕ) := openPathSmoothClippedEnergyLogRatio (n := m n) (‖z n‖ ^ 2) r (W n) (T n)
  let U (n : ℕ) (x : X n) := A n (e n x)
  let G (n : ℕ) := openKernelSmoothClippedHomogeneousLogRatio (n := m n) (w n) (z n) (T n)
  let P (n : ℕ) := openKernelSmoothClippedHomogeneousAngularLogRatio (n := m n) (w n) (z n) (T n)
  let _ : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ by unfold ν openPathFlatQuadraticIncrementLaw; infer_instance
  let _ : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (e n).symm.measurable.aemeasurable).mpr
      (show IsProbabilityMeasure (ν n) from inferInstance)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hT₁ (n : ℕ) : 1 ≤ T n := one_le_openPathLogCubeCutoff (hW n)
  have hT (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT₁ n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hNear := eventually_openKernel_radius_le_twentyOneFiftieths w hw z hRadius
  have hTs : ∀ᶠ n in atTop, 2 * T n ≤ s n := by
    have h : Tendsto (fun n ↦ T n / s n) atTop (𝓝 0) := by
      simpa only [pow_one] using tendsto_openPathLogCubeCutoff_pow_div_sqrt hWidth 1
    filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    have hh := ((div_lt_iff₀ (hs n)).mp hn).le
    linarith only [hh]
  have hSize : ∀ᶠ n in atTop, M n ≤ W n := by
    filter_upwards [hScale.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    exact ((div_le_iff₀ (hWp n)).mp hn.le).trans_eq (one_mul _)
  have hFM (n : ℕ) : Measurable (F n) := measurable_openKernelClippedHomogeneousLogRatio _ _ _ _
  have hGM (n : ℕ) : Measurable (G n) := measurable_openKernelSmoothClippedHomogeneousLogRatio _ _
  have hAM (n : ℕ) : Measurable (A n) := (contDiff_openPathSmoothClippedEnergyLogRatio _ _ _ _ _).continuous.measurable
  have hUM (n : ℕ) : Measurable (U n) := (hAM n).comp (e n).measurable
  have he (n : ℕ) (x : X n) : G n x = U n x + P n x := openKernelSmoothClippedHomogeneousLogRatio_eq (z n) (hT n) x
  have hPM (n : ℕ) : Measurable (P n) := by
    have hp : P n = fun x ↦ G n x - U n x := by funext x; rw [he]; ring
    rw [hp]
    exact (hGM n).sub (hUM n)
  obtain ⟨C, hC, hLog⟩ := exists_openKernelClippedHomogeneousLogRatio_bounds hB
  let K := (255016 : ℝ)
  let L (n : ℕ) := K / s n
  have hL (n : ℕ) : 0 ≤ L n := div_nonneg (by norm_num [K]) (hs n).le
  have hBox (n : ℕ) (hn : 2 * T n ≤ s n) (x : X n) (i : Fin (m n + 1)) :
      |openPathSmoothScaledClip (W n) (T n) (x i)| ≤ 1 := by
    unfold openPathSmoothScaledClip
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hs n))]
    refine (mul_le_mul_of_nonneg_left ((abs_openPathSmoothClipCoordinate_le (hT n) _).trans
      ((min_le_right _ _).trans hn)) (inv_nonneg.mpr (hs n).le)).trans_eq ?_
    exact inv_mul_cancel₀ (hs n).ne'
  have hLip : ∀ᶠ n in atTop, ∀ x y : X n, |P n x - P n y| ≤ L n * ∑ i, |x i - y i| := by
    filter_upwards [hNear, hTs, hw.eventually_ge_atTop 100] with n hz ht hw' x y
    let a (i : Fin (m n + 1)) := openPathSmoothScaledClip (W n) (T n) (x i)
    let b (i : Fin (m n + 1)) := openPathSmoothScaledClip (W n) (T n) (y i)
    have h := abs_openKernelHomogeneousLogPrefactor_sub_le hw' (z n) hz a b (hBox n ht x) (hBox n ht y)
    have hSum : (∑ i, |a i - b i|) ≤ (s n)⁻¹ * ∑ i, |x i - y i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      unfold a b openPathSmoothScaledClip
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (hs n))]
      exact mul_le_mul_of_nonneg_left (abs_openPathSmoothClipCoordinate_sub_le (hT n) _ _)
        (inv_nonneg.mpr (hs n).le)
    unfold P openKernelSmoothClippedHomogeneousAngularLogRatio
    rw [sub_sub_sub_cancel_right]
    exact (h.trans (mul_le_mul_of_nonneg_left hSum (by norm_num))).trans_eq (by unfold L K; ring)
  have hBounds : ∀ᶠ n in atTop, (∃ C : ℝ, ∀ x, |F n x| ≤ C) ∧ (∃ C : ℝ, ∀ x, |G n x| ≤ C) ∧
      (∃ C : ℝ, ∀ x, |P n x| ≤ C) ∧ (∃ C : ℝ, ∀ x, |U n x| ≤ C) := by
    filter_upwards [hNear, hTs, hRadius, hw.eventually_ge_atTop 100] with n hz ht hR hw'
    let Q := 765000 * |‖z n‖ ^ 2 - 2 / 5|
    have hHard := (hLog (n := m n) hw' (z n) hz hR (hT₁ n) (openPathLogCubeCutoff_le_sqrt (W n))).2
    have hSoft := (hLog (n := m n) hw' (z n) hz hR
      (by linarith only [hT₁ n] : 1 ≤ 2 * T n) ht).2
    have hSum (R : ℝ) (x : X n) : (∑ i, min |x i| R) ≤ M n * R := by
      calc
        _ ≤ ∑ _ : Fin (m n + 1), R := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
        _ = _ := by simp [M]
    let DF := Q + C * T n ^ 2 / s n * (M n * T n)
    let DG := Q + C * (2 * T n) ^ 2 / s n * (M n * (2 * T n))
    let DP := |P n 0| + L n * (M n * (2 * T n))
    have hFb (x : X n) : |F n x| ≤ DF := (hHard x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hSum _ x) (by positivity)))
    have hGb (x : X n) : |G n x| ≤ DG := (hSoft _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hSum _ _) (by positivity)))
    have hPb (x : X n) : |P n x| ≤ DP := by
      let a (i : Fin (m n + 1)) := openPathSmoothScaledClip (W n) (T n) (x i)
      have hPref := abs_openKernelHomogeneousLogPrefactor_sub_le hw' (z n) hz a 0 (hBox n ht x)
        (fun _ ↦ by simp)
      have h0 (i : Fin (m n + 1)) : openPathSmoothScaledClip (W n) (T n) ((0 : X n) i) =
          (0 : Fin (m n + 1) → ℝ) i := by
        change openPathSmoothScaledClip (W n) (T n) 0 = 0
        unfold openPathSmoothScaledClip
        rw [openPathSmoothClipCoordinate_eq (by simpa only [abs_zero] using (hT n).le), mul_zero]
      have hpD : |P n x - P n 0| ≤ K * ∑ i, |a i| := by
        unfold P openKernelSmoothClippedHomogeneousAngularLogRatio
        rw [sub_sub_sub_cancel_right, show (fun i : Fin (m n + 1) ↦ openPathSmoothScaledClip (W n) (T n) ((0 : X n) i)) = 0
          from funext h0]
        simpa only [Pi.zero_apply, sub_zero] using hPref
      have hA (i : Fin (m n + 1)) : |a i| ≤ (s n)⁻¹ * (2 * T n) := by
        unfold a openPathSmoothScaledClip
        rw [abs_mul, abs_of_pos (inv_pos.mpr (hs n))]
        exact mul_le_mul_of_nonneg_left ((abs_openPathSmoothClipCoordinate_le (hT n) _).trans (min_le_right _ _))
          (inv_nonneg.mpr (hs n).le)
      have hS : (∑ i, |a i|) ≤ (s n)⁻¹ * (M n * (2 * T n)) := by
        refine (Finset.sum_le_sum (fun i _ ↦ hA i)).trans_eq ?_
        simp [M, mul_assoc, mul_comm, mul_left_comm]
      have hLp := hpD.trans (mul_le_mul_of_nonneg_left hS (by norm_num [K]))
      calc
        _ = |(P n x - P n 0) + P n 0| := by rw [sub_add_cancel]
        _ ≤ _ := ((abs_add_le _ _).trans (add_le_add hLp le_rfl)).trans_eq (by unfold DP L; ring)
    refine ⟨⟨DF, hFb⟩, ⟨DG, hGb⟩, ⟨DP, hPb⟩, ⟨DG + DP, fun x ↦ ?_⟩⟩
    rw [show U n x = G n x - P n x by rw [he]; ring]
    exact (abs_sub _ _).trans (add_le_add (hGb x) (hPb x))
  obtain ⟨K₁, hK₁, hEnergy⟩ := exists_integral_exp_centered_openPathSmoothClippedEnergyLogRatio_le hB
  obtain ⟨K₂, hK₂, hAngle⟩ := exists_integral_exp_centered_openPathFlat_lipschitz_le
    (q := r) (by norm_num [r]) (by norm_num [r])
  have hUL (t : ℝ) : Tendsto (fun n ↦ ∫ x, Real.exp (t * (U n x - ∫ y, U n y ∂μ n)) ∂μ n) atTop (𝓝 1) := by
    have h := hScale.const_mul (K₁ * t ^ 2)
    rw [mul_zero] at h
    have hR := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at hR
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
      (eventually_one_le_integral_exp_centered_of_bounded μ U hUM (hBounds.mono fun _ h ↦ h.2.2.2) t) ?_
    have hSmall : ∀ᶠ n in atTop, K₁ * t ^ 2 * T n ^ 3 / W n ≤ 1 := by
      have h := (tendsto_openPathLogCubeCutoff_pow_div_sqrt hWidth 3).mul
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWidth))
      rw [mul_zero] at h
      have h' := (h.const_mul (K₁ * t ^ 2)).congr (fun n ↦ by
        change (K₁ * t ^ 2) * (T n ^ 3 / s n * (s n)⁻¹) = K₁ * t ^ 2 * T n ^ 3 / W n
        rw [← show s n ^ 2 = W n from Real.sq_sqrt (hWp n).le]
        ring)
      rw [mul_zero] at h'
      exact (h'.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
    filter_upwards [hTs, hNear, hRadius, hBounds, hSmall] with n ht hz hr hb hsmall
    have hUp : ∀ x, |A n x| ≤ hb.2.2.2.choose := by
      intro x
      have h := hb.2.2.2.choose_spec ((e n).symm x)
      change |A n (e n ((e n).symm x))| ≤ _ at h
      rwa [(e n).apply_symm_apply] at h
    have hC := hEnergy (n := m n) ⟨sq_nonneg _, hz.trans (by norm_num)⟩ (hWp n) (hT n) ht hr hUp t hsmall
    have hAeq : (∫ x, U n x ∂μ n) = ∫ x, A n x ∂ν n := by
      change (∫ x, U n x ∂(ν n).map (e n).symm) = _
      rw [integral_map (e n).symm.measurable.aemeasurable (hUM n).aestronglyMeasurable]
      apply integral_congr_ae
      exact ae_of_all _ fun y ↦ congrArg (A n) ((e n).apply_symm_apply y)
    rw [hAeq]
    have hMeas : Measurable (fun x ↦ Real.exp (t * (U n x - ∫ x, A n x ∂ν n))) :=
      (((hUM n).sub_const _).const_mul t).exp
    change (∫ x, Real.exp (t * (U n x - ∫ x, A n x ∂ν n)) ∂(ν n).map (e n).symm) ≤ _
    rw [integral_map (e n).symm.measurable.aemeasurable hMeas.aestronglyMeasurable]
    simpa only [U, (e n).apply_symm_apply, Function.comp_def, M] using hC
  have hPL (t : ℝ) : Tendsto (fun n ↦ ∫ x, Real.exp (t * (P n x - ∫ y, P n y ∂μ n)) ∂μ n) atTop (𝓝 1) := by
    have h := hScale.const_mul (t ^ 2 * (K * K₂) ^ 2)
    rw [mul_zero] at h
    have hR := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at hR
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
      (eventually_one_le_integral_exp_centered_of_bounded μ P hPM (hBounds.mono fun _ h ↦ h.2.2.1) t) ?_
    filter_upwards [hLip, hBounds] with n hp hb
    refine (hAngle (m n) (hL n) (hPM n) hb.2.2.1.choose_spec hp t).trans_eq ?_
    change Real.exp (M n * t ^ 2 * (L n * K₂) ^ 2) =
      Real.exp (t ^ 2 * (K * K₂) ^ 2 * (M n / W n))
    congr 1
    unfold L
    rw [← show s n ^ 2 = W n from Real.sq_sqrt (hWp n).le]
    field_simp [(hs n).ne']
  have hGL (t : ℝ) : Tendsto (fun n ↦ ∫ x, Real.exp (t * (G n x - ∫ y, G n y ∂μ n)) ∂μ n) atTop (𝓝 1) := by
    have h := tendsto_integral_exp_centered_add μ U P hUM hPM
      (hBounds.mono fun _ h ↦ ⟨h.2.2.2, h.2.2.1⟩) hUL hPL t
    simpa only [he] using h
  obtain ⟨C', hC', hSparse⟩ := exists_abs_openKernelSmoothClippedHomogeneousLogRatio_sub_hard_le hB
  let D (n : ℕ) (x : X n) := C' * (2 * T n / s n) * openPathLargeCoordinateSquareSum (T n) x
  have hD (n : ℕ) : Measurable (D n) := (measurable_openPathLargeCoordinateSquareSum _).const_mul _
  have hPoint : ∀ᶠ n in atTop, ∀ x, |F n x - G n x| ≤ D n x := by
    filter_upwards [hNear, hTs, hRadius, hw.eventually_ge_atTop 100] with n hz ht hR hw' x
    rw [abs_sub_comm]
    exact hSparse (n := m n) hw' (z n) hz hR (hT₁ n) ht x
  have hDExp (t : ℝ) (ht : 0 ≤ t) :
      (∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (t * D n x)) (μ n)) ∧
        Tendsto (fun n ↦ ∫ x, Real.exp (t * D n x) ∂μ n) atTop (𝓝 1) := by
    let b (n : ℕ) := (2 * t * C') * (T n / s n)
    have hb (n : ℕ) : 0 ≤ b n := by unfold b; positivity [(hT n).le]
    have hGap : ∀ᶠ n in atTop, b n ≤ 1 / 18 := by
      have hT' : Tendsto (fun n ↦ T n / s n) atTop (𝓝 0) := by
        simpa only [pow_one] using tendsto_openPathLogCubeCutoff_pow_div_sqrt hWidth 1
      have h := hT'.const_mul (2 * t * C')
      rw [mul_zero] at h
      exact (h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 18))).mono fun _ hn ↦ hn.le
    have hEq (n : ℕ) (x : X n) : t * D n x = b n * openPathLargeCoordinateSquareSum (T n) x := by unfold D b; ring
    have hB : ∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (t * D n x)) (μ n) ∧
        (∫ x, Real.exp (t * D n x) ∂μ n) ≤
          Real.exp (2 * (W n * Real.exp (-((1 / 18) * T n ^ 2)))) := by
      filter_upwards [hGap, hSize] with n hn hSize'
      simp_rw [hEq]
      obtain ⟨hI, hB⟩ := openPathFlatGaussian_exp_largeCoordinateSquareSum_le
        (n := m n) (hT n).le (hn.trans (by norm_num))
      refine ⟨hI, hB.trans ?_⟩
      let d := 2 * Real.exp (-(1 / 9 - b n) * T n ^ 2)
      let v := 2 * Real.exp (-((1 / 18) * T n ^ 2))
      have hd : 0 ≤ d := by unfold d; positivity
      have hv : 0 ≤ v := by unfold v; positivity
      have hD : d ≤ v := by
        unfold d v
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have h := mul_le_mul_of_nonneg_right (show (1 / 18 : ℝ) ≤ 1 / 9 - b n by linarith only [hn])
          (sq_nonneg (T n))
        nlinarith only [h]
      have hBase : 1 + d ≤ Real.exp v := (add_le_add le_rfl hD).trans
        ((add_comm _ _).le.trans (Real.add_one_le_exp v))
      change (1 + d) ^ (m n + 1) ≤ _
      refine (pow_le_pow_left₀ (by positivity) hBase _).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hSize' hv).trans_eq (by unfold v; ring))
    refine ⟨hB.mono fun _ h ↦ h.1, ?_⟩
    have h := (tendsto_width_pow_mul_exp_neg_openPathLogCubeCutoff_sq hWidth 1
      (b := 1 / 18) (by norm_num)).const_mul (2 : ℝ)
    simp only [mul_zero, pow_one] at h
    have hTop := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at hTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop ?_ (hB.mono fun _ h ↦ h.2)
    filter_upwards [hB] with n hn
    have h := integral_mono (integrable_const (1 : ℝ)) hn.1 fun x ↦ ?_
    · simpa [measureReal_def] using h
    rw [hEq]
    exact Real.one_le_exp (mul_nonneg (hb n) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
  exact tendsto_integral_exp_centered_of_sparse_difference μ F G D hFM hGM hD
    (hBounds.mono fun _ h ↦ ⟨h.1, h.2.1⟩) hPoint hGL hDExp t

end NHBandPoisson
