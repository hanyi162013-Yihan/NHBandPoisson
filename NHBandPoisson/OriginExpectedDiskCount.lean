module

public import NHBandPoisson.RingOpenDensityBallMeans
public import NHBandPoisson.PeriodicEigenlineWindowCollarBound
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Order.IntermediateValue

/-! The expected spectral count is continuous in the disk radius. A
positive density at zero gives an explicit microscopic count level. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

theorem absolutelyContinuous_expectedSpectrum_matrixLaw (hW : 0 < W) (hL : 0 < L) :
    expectedSpectrum (matrixLaw W L) ≪ (volume : Measure ℂ) := by
  rw [matrixLaw_eq_map_independentTraceShift hW hL,
    expectedSpectrum_scalarShift_eq_withDensity _ (traceShiftVariance_pos hW hL)]
  exact withDensity_absolutelyContinuous _ _

theorem continuous_expectedSpectrum_real_ball (hW : 0 < W) (hL : 0 < L) (z : ℂ) :
    Continuous (fun r ↦ (expectedSpectrum (matrixLaw W L)).real (ball z r)) := by
  let μ := expectedSpectrum (matrixLaw W L)
  apply continuous_iff_continuousAt.mpr
  intro r
  have hSphere : μ (sphere z r) = 0 :=
    absolutelyContinuous_expectedSpectrum_matrixLaw hW hL (Measure.addHaar_sphere (volume : Measure ℂ) z r)
  have hAvoid : ∀ᵐ w ∂μ, w ∉ sphere z r := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hSphere
  have h : Tendsto (fun s ↦ μ (ball z s)) (𝓝 r) (𝓝 (μ (ball z r))) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ measurableSet_ball
      (fun _ ↦ measurableSet_ball)
    filter_upwards [hAvoid] with w hw
    have hne : dist w z ≠ r := fun he ↦ hw he
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs : ∀ᶠ s in 𝓝 r, dist w z < s := Ioi_mem_nhds hlt
      exact hs.mono fun _ hs' ↦ iff_of_true hs' hlt
    · have hs : ∀ᶠ s in 𝓝 r, s < dist w z := Iio_mem_nhds hgt
      exact hs.mono fun _ hs' ↦ iff_of_false (not_lt_of_gt hs') (not_lt_of_gt hgt)
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h

theorem expectedSpectrum_real_eq_integral_eigenvalueCountIn (U : Set ℂ) (hU : MeasurableSet U) :
    (expectedSpectrum (matrixLaw W L)).real U =
      ∫ A : BandMatrix W L, (eigenvalueCountIn A U : ℝ) ∂matrixLaw W L := by
  rw [measureReal_def, expectedSpectrum_apply_eq_expected_count (matrixLaw W L) hU,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_eigenvalueCountIn_real _ hU)
      (ae_of_all _ fun _ ↦ Nat.cast_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

theorem expectedSpectrum_real_eq_integral_scaledBandWindowCount (U : Set ℂ) (hU : MeasurableSet U) :
    (expectedSpectrum (matrixLaw W L)).real U =
      ∫ A : BandMatrix W L, (scaledBandWindowCount 1 0 U A : ℝ) ∂matrixLaw W L := by
  rw [expectedSpectrum_real_eq_integral_eigenvalueCountIn _ hU]
  apply integral_congr_ae
  apply ae_of_all
  intro A
  have hU' : (fun w : ℂ ↦ (↑(1 : ℝ) : ℂ) * (w - 0)) ⁻¹' U = U := by
    ext w
    simp
  simpa only [hU'] using eigenvalueCountIn_unfolded_window_preimage 1 0 U A

theorem expectedSpectrum_real_ball_eq_finiteRingDensity
    (hW : 0 < W) (hL : 0 < L) (z : ℂ) (r : ℝ) :
    (expectedSpectrum (matrixLaw W L)).real (ball z r) =
      ((W * L : ℕ) : ℝ) * ∫ w in ball z r, (finiteRingDensity W L w).toReal := by
  rw [expectedSpectrum_real_eq_integral_eigenvalueCountIn _ measurableSet_ball]
  apply integral_eigenvalueCountIn_eq_density _ measurableSet_ball
    ((measurable_gaussianSpectrumDensity _ _).const_mul _) (finiteRingDensity_ne_top hW hL)
  rw [expectedSpectrum_apply_eq_expected_count _ measurableSet_ball]
  exact expectedRingDiskCount_eq_density hW hL z r

theorem radius_le_one_of_le_two_div_sqrt_size {r : ℝ} (hN : 4 ≤ W * L)
    (hr : r ≤ 2 / Real.sqrt (((W * L : ℕ) : ℝ))) : r ≤ 1 := by
  have hN' : (4 : ℝ) ≤ ((W * L : ℕ) : ℝ) := by exact_mod_cast hN
  have hPos : (0 : ℝ) < ((W * L : ℕ) : ℝ) := (by norm_num : (0 : ℝ) < 4).trans_le hN'
  apply hr.trans ((div_le_iff₀ (Real.sqrt_pos.mpr hPos)).mpr ?_)
  rw [one_mul]
  exact (Real.le_sqrt (by norm_num) hPos.le).mpr (by norm_num; simpa only [Nat.cast_mul] using hN')

theorem length_mul_sq_le_of_le_two_div_sqrt_size (hW : 0 < W) (hL : 0 < L)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2 / Real.sqrt (((W * L : ℕ) : ℝ))) :
    (L : ℝ) * r ^ 2 ≤ 4 / (W : ℝ) := by
  have hN : (0 : ℝ) < ((W * L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hW hL)
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have he := pow_le_pow_left₀ hr hr' 2
  rw [div_pow, Real.sq_sqrt hN.le, Nat.cast_mul] at he
  calc
    (L : ℝ) * r ^ 2 ≤ (L : ℝ) * (2 ^ 2 / ((W : ℝ) * (L : ℝ))) :=
      mul_le_mul_of_nonneg_left he hLp.le
    _ = 4 / (W : ℝ) := by
      field_simp [hLp.ne']
      norm_num

theorem exists_origin_disk_expected_count (hW : 0 < W) (hL : 4 ≤ L)
    (hDensity : 1 / (2 * Real.pi) ≤ (finiteRingDensity W L 0).toReal)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3 / (4 * Real.exp 24)) :
    ∃ r > 0, r ≤ 2 / Real.sqrt (((W * L : ℕ) : ℝ)) ∧
      (expectedSpectrum (matrixLaw W L)).real (ball 0 r) = τ := by
  have hL' : 0 < L := by omega
  let N : ℝ := ((W * L : ℕ) : ℝ)
  let R := 2 / Real.sqrt N
  let d := (finiteRingDensity W L 0).toReal
  let C := 8 * Real.exp 24 / 3
  let F (r : ℝ) := (expectedSpectrum (matrixLaw W L)).real (ball 0 r)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hW hL')
  have hR : 0 < R := div_pos (by norm_num) (Real.sqrt_pos.mpr hN)
  have hC : 0 < C := by dsimp [C]; positivity
  have hScale : N * R ^ 2 = 4 := by
    dsimp only [R]
    rw [div_pow, Real.sq_sqrt hN.le]
    field_simp
    norm_num
  have hVar := (finiteRingDensity_local_variation hW hL 0 hR hScale.le
    (ζ := 0) (by simpa only [norm_zero] using (half_pos hR).le)).1
  change d ≤ C * ((∫ w in ball 0 R, (finiteRingDensity W L w).toReal) / (Real.pi * R ^ 2)) at hVar
  have hInt : F R = N * ∫ w in ball 0 R, (finiteRingDensity W L w).toReal :=
    expectedSpectrum_real_ball_eq_finiteRingDensity hW hL' 0 R
  have hLower : 4 * Real.pi * d ≤ C * F R := by
    have h := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hR))).mp (show d ≤
        (C * ∫ w in ball 0 R, (finiteRingDensity W L w).toReal) / (Real.pi * R ^ 2) by
          simpa only [mul_div_assoc] using hVar)) hN.le
    calc
      4 * Real.pi * d = N * (d * (Real.pi * R ^ 2)) := by
        rw [← hScale]
        ring
      _ ≤ N * (C * ∫ w in ball 0 R, (finiteRingDensity W L w).toReal) := h
      _ = C * F R := by rw [hInt]; ring
  have hF : 3 / (4 * Real.exp 24) ≤ F R := by
    have hTwo : (2 : ℝ) ≤ 4 * Real.pi * d := by
      calc
        (2 : ℝ) = 4 * Real.pi * (1 / (2 * Real.pi)) := by
          field_simp [Real.pi_ne_zero]
          norm_num
        _ ≤ 4 * Real.pi * d := mul_le_mul_of_nonneg_left hDensity (by positivity)
    have he : C * (3 / (4 * Real.exp 24)) = 2 := by
      dsimp only [C]
      field_simp [(Real.exp_pos (24 : ℝ)).ne']
      ring
    exact le_of_mul_le_mul_left (he.trans_le (hTwo.trans hLower)) hC
  have hZero : F 0 = 0 := by simp [F]
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (f := F) hR.le
    (continuous_expectedSpectrum_real_ball hW hL' 0).continuousOn
    (show τ ∈ Icc (F 0) (F R) by rw [hZero]; exact ⟨hτ.le, hτ'.trans hF⟩)
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, hr.2, he⟩
  intro hr0
  rw [← hr0, hZero] at he
  exact hτ.ne' he.symm

end NHBandPoisson
