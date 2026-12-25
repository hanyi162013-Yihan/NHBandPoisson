module

public import NHBandPoisson.RingProfileSpectralContinuity
public import NHBandPoisson.NormalizedDensityTotalVariationLimit
public import NHBandPoisson.MeasureTotalVariationMapProduct

/-! The full pointwise ring eigenline law is continuous in total
variation at every spectral parameter. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal

namespace NHBandPoisson

theorem ringJacobianPrefactor_ne_top_spectral (m k : ℕ) (z : ℂ) (y : RingIncrements (k+1)) :
    ringJacobianPrefactor m k z y ≠ ∞ := by
  let x := (pinnedIncrementEquiv k).symm y
  change expectedInvariantJacobian z (alignedVector (0:Fin (m+2)) (pinnedProfileMass x)) ≠ ∞
  rw [expectedInvariantJacobian_eq_aligned_rowMoments (0:Fin (k+1)) _ _ _ (pinnedProfileMass_pos x) rfl]
  exact ENNReal.ofReal_ne_top

theorem ringProfileWeight_ne_top_spectral (m k : ℕ) (z : ℂ) (y : RingIncrements (k+1)) :
    ringProfileWeight m k z y ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ringJacobianPrefactor_ne_top_spectral m k z y)

theorem continuous_ringProfileWeight_spectral (m k : ℕ) (y : RingIncrements (k+1)) :
    Continuous (fun z ↦ ringProfileWeight m k z y) := by
  have hE : Continuous (fun w : ℂ ↦
      ENNReal.ofReal (Real.exp (-((m+2:ℕ):ℝ)*periodicEnergy (‖w‖^2) y.val))) := by
    apply ENNReal.continuous_ofReal.comp
    unfold periodicEnergy localEnergy ratioEnergy
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro z
  exact ENNReal.Tendsto.mul (hE.tendsto z) (Or.inr (ringJacobianPrefactor_ne_top_spectral m k z y))
    ((continuous_ringJacobianPrefactor_spectral m k y).tendsto z) (Or.inr ENNReal.ofReal_ne_top)

theorem continuous_logProfileWeight_spectral (m k : ℕ) (x : Fin k → ℝ) :
    Continuous (fun z ↦ logProfileWeight m k (z,x)) := by
  let y := pinnedIncrementEquiv k x
  have hP : Continuous (profileSpectralWeight m k) := by
    unfold profileSpectralWeight
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  simp_rw [logProfileWeight_eq_ringProfileWeight]
  apply continuous_iff_continuousAt.mpr
  intro z
  exact ENNReal.Tendsto.mul (hP.tendsto z) (Or.inr (ringProfileWeight_ne_top_spectral m k z y))
    ((continuous_ringProfileWeight_spectral m k y).tendsto z) (Or.inr ENNReal.ofReal_ne_top)

theorem ae_separatedProfileRadialWeight_ne_top (m k : ℕ) :
    ∀ᵐ p : FreeBlockChart m k ∂volume, separatedProfileRadialWeight p ≠ ∞ := by
  filter_upwards [ae_blockMass_freeBlockChartVector_pos m k] with p hp
  have h₀ : 0 < (1+directionLengthSq p.1)^(m+1) := by
    have hn : 0 ≤ directionLengthSq p.1 := by unfold directionLengthSq; positivity
    exact pow_pos (by linarith only [hn]) _
  unfold separatedProfileRadialWeight
  apply ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr h₀))
  apply ENNReal.prod_ne_top
  intro b _
  apply ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ?_)
  have h : 0 < directionLengthSq (p.2 b) := by
    change 0 < blockMass (freeBlockChartVector p) b.succ
    exact hp b.succ
  exact pow_pos h _

theorem ae_continuous_pinnedLineSliceDensity_spectral (m k : ℕ) :
    ∀ᵐ p : FreeBlockChart (m+1) k ∂volume, Continuous (fun z ↦ pinnedLineSliceDensity (m+1) k (z,p)) := by
  filter_upwards [ae_separatedProfileRadialWeight_ne_top (m+1) k] with p hp
  let x := separatedLogMassProfile p
  let y := pinnedIncrementEquiv k x
  have hW (z : ℂ) : logProfileWeightWidth (m+1) k (z,x) ≠ ∞ := by
    change logProfileWeight m k (z,x) ≠ ∞
    rw [logProfileWeight_eq_ringProfileWeight]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ringProfileWeight_ne_top_spectral m k z y)
  apply continuous_iff_continuousAt.mpr
  intro z
  exact ENNReal.Tendsto.mul (tendsto_const_nhds (x := separatedProfileRadialWeight p)) (Or.inr (hW z))
    ((continuous_logProfileWeight_spectral m k x).tendsto z) (Or.inr hp)

theorem continuous_pinnedLineSlicePartition_spectral (m k : ℕ) (hk : 4 ≤ k+1) :
    Continuous (densityPartition volume (pinnedLineSliceDensity (m+1) k)) := by
  have hD (z : ℂ) : densityPartition volume (pinnedLineSliceDensity (m+1) k) z =
      ENNReal.ofReal ((pinnedChartMassConstantWidth (m+1) k).toReal*
        (pinnedProfilePartition (m+1) k z).toReal) := by
    rw [pinnedLineSlicePartition_eq,← ENNReal.toReal_mul,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (pinnedChartMassConstantWidth_ne_top _ _)
        (pinnedProfilePartition_ne_top _ _ hk z))]
  change Continuous (fun z : ℂ ↦ densityPartition volume (pinnedLineSliceDensity (m+1) k) z)
  simp_rw [hD]
  exact ENNReal.continuous_ofReal.comp ((continuous_pinnedProfilePartition_toReal_spectral m k hk).const_mul _)

set_option maxHeartbeats 5300000 in
theorem tendsto_tvDist_pinnedLineChartLaw_spectral_sequence
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℕ → ℂ) (z₀ : ℂ) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n ↦ tvDist (pinnedLineChartLaw (m+1) k (z n)) (pinnedLineChartLaw (m+1) k z₀))
      atTop (𝓝 0) := by
  have hP (w : ℂ) : densityPartition volume (pinnedLineSliceDensity (m+1) k) w ≠ 0 ∧
      densityPartition volume (pinnedLineSliceDensity (m+1) k) w ≠ ∞ := by
    rw [pinnedLineSlicePartition_eq]
    exact ⟨mul_ne_zero (pinnedChartMassConstantWidth_ne_zero _ _)
      (pinnedProfilePartition_pos_allSpectral _ _ hk w).ne',
      ENNReal.mul_ne_top (pinnedChartMassConstantWidth_ne_top _ _)
        (pinnedProfilePartition_ne_top _ _ hk w)⟩
  exact tendsto_tvDist_normalizedDensityMeasure_of_ae_tendsto volume
    (pinnedLineSliceDensity (m+1) k) (measurable_pinnedLineSliceDensity _ _) 0 z z₀
    (fun n ↦ hP (z n)) (hP z₀) ((continuous_pinnedLineSlicePartition_spectral m k hk).tendsto z₀ |>.comp hz)
    ((ae_continuous_pinnedLineSliceDensity_spectral m k).mono fun _ hp ↦ (hp.tendsto z₀).comp hz)

theorem tendsto_tvDist_rightPointwiseEigenlineKernel_spectral_sequence
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℕ → ℂ) (z₀ : ℂ) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n ↦ tvDist (rightPointwiseEigenlineKernel (m+1) k (z n))
      (rightPointwiseEigenlineKernel (m+1) k z₀)) atTop (𝓝 0) := by
  have h := tendsto_tvDist_pinnedLineChartLaw_spectral_sequence m k hk z z₀ hz
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) h
  have hP (w : ℂ) : IsProbabilityMeasure (pinnedLineChartLaw (m+1) k w) := by
    apply isProbabilityMeasure_normalizedDensityMeasure
    rw [pinnedLineSlicePartition_eq]
    exact ENNReal.mul_ne_top (pinnedChartMassConstantWidth_ne_top _ _) (pinnedProfilePartition_ne_top _ _ hk w)
  let _ := hP (z n)
  let _ := hP z₀
  rw [rightPointwiseEigenlineKernel, Kernel.map_apply _ measurable_freeBlockChartLine,
    Kernel.map_apply _ measurable_freeBlockChartLine]
  exact tvDist_map_le_of_measurable _ _ measurable_freeBlockChartLine

theorem tendsto_tvDist_rightPointwiseEigenlineKernel_spectral_at
    (m k : ℕ) (hk : 4 ≤ k+1) (z₀ : ℂ) :
    Tendsto (fun z ↦ tvDist (rightPointwiseEigenlineKernel (m+1) k z)
      (rightPointwiseEigenlineKernel (m+1) k z₀)) (𝓝 z₀) (𝓝 0) := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  exact fun z hz ↦ tendsto_tvDist_rightPointwiseEigenlineKernel_spectral_sequence m k hk z z₀ hz

end NHBandPoisson
