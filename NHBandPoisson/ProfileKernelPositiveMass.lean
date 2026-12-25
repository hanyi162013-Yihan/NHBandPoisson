module

public import NHBandPoisson.RingPointwiseProfileIntegral
public import NHBandPoisson.OpenPointwiseEigenlineKernel

/-! Every block has positive mass in both pointwise right-eigenline
laws, at arbitrary spectral points. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

private theorem normalizedDensityMeasure_absolutelyContinuous {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] {μ : Measure X} {D : Z × X → ℝ≥0∞}
    (a : X) {z : Z} (hP : densityPartition μ D z≠0) :
    normalizedDensityMeasure μ D a z ≪ μ := by
  unfold normalizedDensityMeasure
  rw [ite_eq_right hP]
  exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

private theorem ae_mapped_freeBlockChartLine_pos {m n : ℕ} {ν : Measure (FreeBlockChart m n)}
    (hν : ν ≪ volume) :
    ∀ᵐ P ∂ν.map freeBlockChartLine, ∀ b,0<markedBlockMass P b := by
  have hSet : MeasurableSet {P : BandMatrix (m+1) (n+1) | ∀ b,0<markedBlockMass P b} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun b ↦
      measurableSet_lt (measurable_const (a := (0:ℝ))) (continuous_markedBlockMass b).measurable
  apply (ae_map_iff measurable_freeBlockChartLine.aemeasurable hSet).mpr
  filter_upwards [hν.ae_le (ae_blockMass_freeBlockChartVector_pos m n)] with p hp b
  rw [freeBlockChartLine,markedBlockMass_lineProjector,
    blockMass_unitLineRepresentative (freeBlockChartVector_ne_zero p)]
  exact div_pos (hp b) (totalMass_pos (freeBlockChartVector_ne_zero p))

theorem ae_rightPointwiseEigenlineKernel_blockMass_pos (m n : ℕ) (hℓ : 4≤n+1) (z : ℂ) :
    ∀ᵐ P ∂rightPointwiseEigenlineKernel m n z, ∀ b,0<markedBlockMass P b := by
  rw [rightPointwiseEigenlineKernel,Kernel.map_apply _ measurable_freeBlockChartLine]
  apply ae_mapped_freeBlockChartLine_pos
  apply normalizedDensityMeasure_absolutelyContinuous
  rw [pinnedLineSlicePartition_eq]
  exact mul_ne_zero (pinnedChartMassConstantWidth_ne_zero m n)
    (pinnedProfilePartition_pos_allSpectral m n hℓ z).ne'

theorem ae_openRightPointwiseEigenlineKernel_blockMass_pos (m n : ℕ) (z : ℂ) :
    ∀ᵐ P ∂openRightPointwiseEigenlineKernel m n z, ∀ b,0<markedBlockMass P b := by
  rw [openRightPointwiseEigenlineKernel,Kernel.map_apply _ measurable_freeBlockChartLine]
  apply ae_mapped_freeBlockChartLine_pos
  apply normalizedDensityMeasure_absolutelyContinuous
  rw [openPinnedLineSlicePartition_eq]
  exact mul_ne_zero (pinnedChartMassConstantWidth_ne_zero m n)
    (openPinnedProfilePartition_pos_ne_top m n z).1.ne'

end NHBandPoisson
