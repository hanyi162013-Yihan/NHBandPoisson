module

public import NHBandPoisson.RevisedOpenMarkedDisk

/-! Continuity of the open marked density and removal of the spectral
disk average in the block-summed insertions. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson.RevisedOpen

variable {W ℓ : ℕ}

theorem continuous_radial_tail (μ : Measure ℂ) [IsFiniteMeasure μ] (hac : μ ≪ volume) :
    Continuous (fun z : ℂ ↦ μ.real {w : ℂ | ‖z‖ < ‖w‖}) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hSphere : μ (sphere 0 ‖z‖)=0 := hac (Measure.addHaar_sphere volume _ _)
  have hAvoid : ∀ᵐ w ∂μ, w ∉ sphere 0 ‖z‖ := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using hSphere
  have hS (x : ℂ) : MeasurableSet {w : ℂ | ‖x‖<‖w‖} :=
    measurableSet_lt measurable_const measurable_id.norm
  have h : Tendsto (fun x : ℂ ↦ μ {w : ℂ | ‖x‖ < ‖w‖}) (𝓝 z)
      (𝓝 (μ {w : ℂ | ‖z‖ < ‖w‖})) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ (hS _) hS
    filter_upwards [hAvoid] with w hw
    have hne : ‖w‖ ≠ ‖z‖ := by simpa [mem_sphere] using hw
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs : ∀ᶠ x in 𝓝 z, ‖w‖ < ‖x‖ := continuous_norm.continuousAt.eventually (Ioi_mem_nhds hlt)
      exact hs.mono fun _ hx ↦ iff_of_false (not_lt_of_gt hx) (not_lt_of_gt hlt)
    · have hs : ∀ᶠ x in 𝓝 z, ‖x‖ < ‖w‖ := continuous_norm.continuousAt.eventually (Iio_mem_nhds hgt)
      exact hs.mono fun _ hx ↦ iff_of_true hx hgt
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h

theorem continuous_columnOpenMarked (hW : 0<W) (hℓ : 0<ℓ) :
    Continuous (fun z ↦ (columnOpenMarked W ℓ z).toReal) := by
  let ν := expectedSpectrum (openMatrixLaw W ℓ)
  have hac : ν ≪ volume := by
    apply Measure.AbsolutelyContinuous.mk
    intro S hS h0
    unfold ν
    rw [expectedSpectrum_openMatrixLaw_apply hW hℓ hS,Measure.restrict_eq_zero.mpr h0]
    simp
  simp only [columnOpenMarked,openMarkedDensity_one_eq_spectralTail hW hℓ,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg Real.pi_pos.le)]
  exact continuous_const.mul ((continuous_radial_tail ν hac).div_const _)

theorem blockMean_limit (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) :
    Tendsto (fun r ↦ ∑ b,blockMean hW hℓ b z r) (𝓝[>] 0)
      (𝓝 ((columnOpenMarked W ℓ z).toReal)) := by
  simp_rw [blockMean_sum]
  exact column_densityBallMean_limit (continuous_columnOpenMarked hW hℓ) z

theorem blockMean_eventually (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      |(∑ b,blockMean hW hℓ b z r) - (columnOpenMarked W ℓ z).toReal| ≤ (W:ℝ)⁻¹^5 := by
  filter_upwards [Metric.tendsto_nhds.mp (blockMean_limit hW hℓ z)
    ((W:ℝ)⁻¹^5) (by positivity)] with r hr
  exact (show |(∑ b,blockMean hW hℓ b z r)-(columnOpenMarked W ℓ z).toReal| < _ by
    simpa [Real.dist_eq] using hr).le

end NHBandPoisson.RevisedOpen
