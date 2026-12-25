module

public import NHBandPoisson.MeasureKernelTotalVariation
public import NHBandPoisson.RingEigenlineKernelSpectralContinuity

/-! The conditioned eigenpair intensity is the joint law of its
spectral marginal and the corresponding marked eigenline kernel. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal ProbabilityTheory

namespace NHBandPoisson

def orientedRingPointwiseEigenlineKernel (m k : ℕ) (left : Bool) :
    Kernel ℂ (BandMatrix (m+2) (k+1)) :=
  if left then leftPointwiseEigenlineKernel (m+1) k else rightPointwiseEigenlineKernel (m+1) k

theorem isMarkovKernel_orientedRingPointwiseEigenlineKernel (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) :
    IsMarkovKernel (orientedRingPointwiseEigenlineKernel m k left) := by
  cases left
  · exact isMarkovKernel_rightPointwiseEigenlineKernel _ _ hk
  · exact isMarkovKernel_leftPointwiseEigenlineKernel _ _ hk

theorem orientedRingEigenpairCountingMeasure_fst (W L : ℕ) (left : Bool) :
    (orientedRingEigenpairCountingMeasure W L left).fst = expectedSpectrum (matrixLaw W L) := by
  ext A hA
  rw [Measure.fst,Measure.map_apply measurable_fst hA]
  have he : Prod.fst ⁻¹' A = A ×ˢ (univ : Set (BandMatrix W L)) := by ext; simp
  rw [he]
  cases left
  · exact rightEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum hA
  · exact leftEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum hA

set_option maxHeartbeats 5300000 in
theorem orientedRingEigenpairCountingMeasure_eq_compProd
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) :
    orientedRingEigenpairCountingMeasure (m+2) (k+1) left =
      (expectedSpectrum (matrixLaw (m+2) (k+1))) ⊗ₘ orientedRingPointwiseEigenlineKernel m k left := by
  let P := orientedRingEigenpairCountingMeasure (m+2) (k+1) left
  let K := orientedRingPointwiseEigenlineKernel m k left
  let _ : IsMarkovKernel K := isMarkovKernel_orientedRingPointwiseEigenlineKernel m k hk left
  let D (z : ℂ) := pinnedChartMassConstantWidth (m+1) k*pinnedProfilePartition (m+1) k z
  have hD : Measurable D := (measurable_pinnedProfilePartition (m+1) k).const_mul _
  change P = (expectedSpectrum (matrixLaw (m+2) (k+1))) ⊗ₘ K
  rw [← orientedRingEigenpairCountingMeasure_fst _ _ left]
  refine measure_eq_fst_compProd_of_lintegral P volume K
    (if left then (Complex.conjCLE : ℂ → ℂ) else id)
    (by
      cases left
      · exact measurable_id
      · exact Complex.conjCLE.continuous.measurable) D hD ?_
  intro F hF
  cases left
  · exact lintegral_countingMeasure_rightPointwiseEigenlineKernel _ _ hk hF
  · exact lintegral_countingMeasure_leftPointwiseEigenlineKernel _ _ hk hF

theorem cond_orientedRingEigenpairCountingMeasure_eq_compProd
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U) :
    ProbabilityTheory.cond (orientedRingEigenpairCountingMeasure (m+2) (k+1) left) (U ×ˢ univ) =
      (ProbabilityTheory.cond (expectedSpectrum (matrixLaw (m+2) (k+1))) U) ⊗ₘ
        orientedRingPointwiseEigenlineKernel m k left := by
  let _ := isMarkovKernel_orientedRingPointwiseEigenlineKernel m k hk left
  rw [orientedRingEigenpairCountingMeasure_eq_compProd m k hk,cond_compProd_prod_univ_eq _ _ hU]

theorem tendsto_tvDist_orientedRingPointwiseEigenlineKernel_spectral_at
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) (z₀ : ℂ) :
    Tendsto (fun z ↦ tvDist (orientedRingPointwiseEigenlineKernel m k left z)
      (orientedRingPointwiseEigenlineKernel m k left z₀)) (𝓝 z₀) (𝓝 0) := by
  cases left
  · exact tendsto_tvDist_rightPointwiseEigenlineKernel_spectral_at m k hk z₀
  · exact (tendsto_tvDist_rightPointwiseEigenlineKernel_spectral_at m k hk (Complex.conjCLE z₀)).comp
      (Complex.conjCLE.continuous.tendsto z₀)

end NHBandPoisson
