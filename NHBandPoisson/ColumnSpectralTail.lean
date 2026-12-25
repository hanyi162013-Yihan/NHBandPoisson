module

public import NHBandPoisson.ColumnDiskBarrier

/-! Apply the disk comparison to the marked and unmarked densities of
each Gaussian ensemble, using the exact spectral tail identity. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

private theorem continuous_real_ball_of_ac (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hac : μ ≪ volume) (z : ℂ) : Continuous fun r ↦ μ.real (ball z r) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  have hSphere : μ (sphere z r) = 0 :=
    hac (Measure.addHaar_sphere (volume : Measure ℂ) z r)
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

private theorem columnSpectrum_total (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] :
    (expectedSpectrum μ).real univ = ((W * L : ℕ) : ℝ) := by
  rw [measureReal_def,expectedSpectrum_apply_eq_expected_count _ MeasurableSet.univ]
  simp [eigenvalueCountIn,mul_comm]

private theorem columnSpectrum_tail (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hac : μ ≪ volume) (z : ℂ) :
    μ.real {w : ℂ | ‖z‖ < ‖w‖} = μ.real univ - μ.real (ball 0 ‖z‖) := by
  rw [← measureReal_compl measurableSet_ball]
  apply measureReal_congr
  have hSphere : μ (sphere 0 ‖z‖) = 0 := hac (Measure.addHaar_sphere volume _ _)
  have hAvoid : ∀ᵐ w ∂μ, w ∉ sphere 0 ‖z‖ := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hSphere
  filter_upwards [hAvoid] with w hw
  have hne : ‖w‖ ≠ ‖z‖ := by simpa [mem_sphere] using hw
  change (‖z‖ < ‖w‖) = (w ∉ ball 0 ‖z‖)
  simp only [mem_ball,dist_zero_right,not_lt]
  exact propext ⟨le_of_lt,fun h ↦ lt_of_le_of_ne h hne.symm⟩

theorem columnDensity_bound (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (hW : 0 < W) (hL : 0 < L) (d σ : ℂ → ℝ≥0∞) (hd : Measurable d)
    (hdf : ∀ z, d z ≠ ∞) (hdc : Continuous fun z ↦ (d z).toReal)
    (hdμ : ∀ {S : Set ℂ}, MeasurableSet S →
      expectedSpectrum μ S = ((W*L:ℕ):ℝ≥0∞) * ∫⁻ z in S, d z)
    (hσ : ∀ z : ℂ, σ z = ((W * L : ℕ) : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal ((expectedSpectrum μ).real {w : ℂ | ‖z‖ < ‖w‖} / Real.pi))
    {δ E : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E)
    (he : ∀ z ∈ bulk δ, |(d z).toReal - (σ z).toReal / (1 - ‖z‖ ^ 2)| ≤ E)
    (z : ℂ) (hz : z ∈ bulk δ) :
    |(d z).toReal - Real.pi⁻¹| ≤ (1 + δ⁻¹) * E := by
  let ν := expectedSpectrum μ
  let N := ((W * L : ℕ) : ℝ)
  have hN : 0 < N := by unfold N; exact_mod_cast Nat.mul_pos hW hL
  have hac : ν ≪ volume := by
    apply Measure.AbsolutelyContinuous.mk
    intro S hS h0
    rw [show ν S = _ from hdμ hS, Measure.restrict_eq_zero.mpr h0]
    simp
  let F (r : ℝ) := columnDiskError ν N r / Real.pi
  have hF : Continuous F :=
    (((continuous_real_ball_of_ac ν hac 0).div_const N).sub
      (continuous_id.pow 2)).div_const _
  have hint (r : ℝ) (hr : 0 ≤ r) :
      F r = ∫ w in ball (0 : ℂ) r, ((d w).toReal - Real.pi⁻¹) / Real.pi := by
    have hInt : IntegrableOn (fun w ↦ (d w).toReal) (ball (0 : ℂ) r) :=
      (hdc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hCount : ν.real (ball (0 : ℂ) r) = N * ∫ w in ball (0 : ℂ) r, (d w).toReal := by
      rw [measureReal_def, show ν (ball 0 r) = _ from hdμ measurableSet_ball,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ← integral_toReal hd.aemeasurable
          (ae_of_all _ fun w ↦ (hdf w).lt_top)]
    have hv : (volume : Measure ℂ).real (ball 0 r) = Real.pi * r ^ 2 := by
      rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
    unfold F columnDiskError
    rw [integral_div, hCount, mul_div_cancel_left₀ _ hN.ne',integral_sub hInt
      (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,smul_eq_mul,hv]
    field_simp
  apply columnDiskError_bound _ hdc F hF hint hδ hE _ z hz
  intro w hw
  have hq : 0 < 1 - ‖w‖ ^ 2 := by linarith [show ‖w‖ ^ 2 ≤ 1 - δ from hw]
  have hs : (σ w).toReal = N⁻¹ * ((N - ν.real (ball 0 ‖w‖)) / Real.pi) := by
    rw [hσ, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg Real.pi_pos.le),
      columnSpectrum_tail _ hac, columnSpectrum_total]
  rw [show (d w).toReal - Real.pi⁻¹ + F ‖w‖ / (1 - ‖w‖ ^ 2) =
      (d w).toReal - (σ w).toReal / (1 - ‖w‖ ^ 2) by
    rw [hs]
    unfold F columnDiskError
    field_simp
    ring]
  exact he w hw

/-- Marked intensities at a fixed spectral point on each graph. -/
def columnRingMarked (W L : ℕ) (z : ℂ) :=
  boxMarkedDensity (fun p : Site W L × Site W L ↦ Adjacent p.1.1 p.2.1) (fun _ ↦ 1) z

def columnOpenMarked (W L : ℕ) (z : ℂ) :=
  boxMarkedDensity (fun p : Site W L × Site W L ↦ OpenAdjacent p.1.1 p.2.1) (fun _ ↦ 1) z

theorem columnRing_bound (hW : 0 < W) (hL : 0 < L) {δ E : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E)
    (he : ∀ z ∈ bulk δ, |(finiteRingDensity W L z).toReal -
      (columnRingMarked W L z).toReal / (1 - ‖z‖ ^ 2)| ≤ E)
    (z : ℂ) (hz : z ∈ bulk δ) :
    |(finiteRingDensity W L z).toReal - Real.pi⁻¹| ≤ (1 + δ⁻¹) * E :=
  columnDensity_bound (matrixLaw W L) hW hL (finiteRingDensity W L) (columnRingMarked W L)
    ((measurable_gaussianSpectrumDensity _ _).const_mul _) (finiteRingDensity_ne_top hW hL)
    (continuous_finiteRingDensity_toReal hW hL) (expectedSpectrum_matrixLaw_apply hW hL)
    (ringMarkedDensity_one_eq_spectralTail hW hL) hδ hE he z hz

theorem columnOpen_bound (hW : 0 < W) (hL : 0 < L) {δ E : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E)
    (he : ∀ z ∈ bulk δ, |(finiteOpenDensity W L z).toReal -
      (columnOpenMarked W L z).toReal / (1 - ‖z‖ ^ 2)| ≤ E)
    (z : ℂ) (hz : z ∈ bulk δ) :
    |(finiteOpenDensity W L z).toReal - Real.pi⁻¹| ≤ (1 + δ⁻¹) * E :=
  columnDensity_bound (openMatrixLaw W L) hW hL (finiteOpenDensity W L) (columnOpenMarked W L)
    ((measurable_gaussianSpectrumDensity _ _).const_mul _) (finiteOpenDensity_ne_top hW hL)
    (continuous_finiteOpenDensity_toReal hW hL) (expectedSpectrum_openMatrixLaw_apply hW hL)
    (openMarkedDensity_one_eq_spectralTail hW hL) hδ hE he z hz

end NHBandPoisson
