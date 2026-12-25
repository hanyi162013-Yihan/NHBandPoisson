module

public import NHBandPoisson.ResidualMatrixEigenlineReadout
public import NHBandPoisson.RingWindowEigenpairProductApproximation

/-! Pointwise eigenline laws and conditioned eigenpair windows inherit
the quantitative comparison for residual matrix laws. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson

variable {W L : ℕ}

theorem tvDist_spectralEigenlineMatrixKernel_map_fst_le_shifted
    (K : Kernel ℂ (BandMatrix W L)) [IsMarkovKernel K] (i : Site W L) (z w : ℂ)
    {X : Type*} [MeasurableSpace X] {f : BandMatrix W L × BandMatrix W L → X} (hf : Measurable f) :
    tvDist ((spectralEigenlineMatrixKernel K i).map (fun p ↦ f p.1) z)
      ((spectralEigenlineMatrixKernel K i).map (fun p ↦ f p.1) w) ≤
        tvDist (shiftedSpectralMatrixLaw K z) (shiftedSpectralMatrixLaw K w) := by
  have hm : Measurable (fun p : TwoLineMatrixMark W L ↦ f p.1) := hf.comp measurable_fst
  rw [Kernel.map_apply _ hm, Kernel.map_apply _ hm]
  exact tvDist_map_spectralEigenlineMatrixKernel_le_shifted K i z w hm

theorem tvDist_orientedRingPointwiseEigenlineKernel_le_residual
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) (z w : ℂ) :
    let i : Site (m+2) (k+1) := (0,0)
    tvDist (orientedRingPointwiseEigenlineKernel m k left z) (orientedRingPointwiseEigenlineKernel m k left w) ≤
      tvDist (shiftedSpectralMatrixLaw (ringPointwiseSpectralMatrixKernel i) z)
        (shiftedSpectralMatrixLaw (ringPointwiseSpectralMatrixKernel i) w) := by
  intro i
  let K := ringPointwiseSpectralMatrixKernel i
  let _ : IsMarkovKernel K := isMarkovKernel_ringPointwiseSpectralMatrixKernel (by omega) hk i
  cases left
  · have h := ringPointwiseJoint_rightMarginal (m+1) k hk
    change (spectralEigenlineMatrixKernel K i).map (fun p ↦ p.1.1) = _ at h
    change tvDist (rightPointwiseEigenlineKernel (m+1) k z) (rightPointwiseEigenlineKernel (m+1) k w) ≤ _
    rw [← h]
    exact tvDist_spectralEigenlineMatrixKernel_map_fst_le_shifted K i z w measurable_fst
  · have h := ringPointwiseJoint_leftMarginal (m+1) k hk
    change (spectralEigenlineMatrixKernel K i).map (fun p ↦ p.1.2) = _ at h
    change tvDist (leftPointwiseEigenlineKernel (m+1) k z) (leftPointwiseEigenlineKernel (m+1) k w) ≤ _
    rw [← h]
    exact tvDist_spectralEigenlineMatrixKernel_map_fst_le_shifted K i z w measurable_snd

theorem tvDist_orientedRingPointwiseEigenlineKernel_le_density_ratio
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) (z w : ℂ) :
    let W := m+2
    let L := k+1
    let d := finiteRingDensity W L
    tvDist (orientedRingPointwiseEigenlineKernel m k left z) (orientedRingPointwiseEigenlineKernel m k left w) ≤
      Real.sqrt (Real.exp (6*(W:ℝ)*((W*L:ℕ):ℝ)*‖z-w‖^2) *
        (d (2*z-w)).toReal*(d w).toReal/(d z).toReal^2-1) :=
  (tvDist_orientedRingPointwiseEigenlineKernel_le_residual m k hk left z w).trans
    (tvDist_shifted_ringPointwiseSpectralMatrixKernel_le_density_ratio (by omega) hk (0,0) z w)

theorem tvDist_openPointwiseEigenlineKernels_le_density_ratio (m k : ℕ) (z w : ℂ) :
    let W := m+1
    let L := k+1
    let d := finiteOpenDensity W L
    let B := Real.sqrt (Real.exp (6*(W:ℝ)*((W*L:ℕ):ℝ)*‖z-w‖^2) *
      (d (2*z-w)).toReal*(d w).toReal/(d z).toReal^2-1)
    tvDist (openRightPointwiseEigenlineKernel m k z) (openRightPointwiseEigenlineKernel m k w) ≤ B ∧
      tvDist (openLeftPointwiseEigenlineKernel m k z) (openLeftPointwiseEigenlineKernel m k w) ≤ B := by
  dsimp only
  let i : Site (m+1) (k+1) := (0,0)
  let K := openPointwiseSpectralMatrixKernel i
  let _ : IsMarkovKernel K :=
    isMarkovKernel_openPointwiseSpectralMatrixKernel (Nat.succ_pos m) (Nat.succ_pos k) i
  have hR : (spectralEigenlineMatrixKernel K i).map (fun p ↦ p.1.1) = _ :=
    openPointwiseJoint_rightMarginal m k
  have hL : (spectralEigenlineMatrixKernel K i).map (fun p ↦ p.1.2) = _ :=
    openPointwiseJoint_leftMarginal m k
  have h := tvDist_shifted_openPointwiseSpectralMatrixKernel_le_density_ratio
    (Nat.succ_pos m) (Nat.succ_pos k) i z w
  rw [← hR, ← hL]
  exact ⟨(tvDist_spectralEigenlineMatrixKernel_map_fst_le_shifted K i z w measurable_fst).trans h,
    (tvDist_spectralEigenlineMatrixKernel_map_fst_le_shifted K i z w measurable_snd).trans h⟩

theorem tvDist_cond_ringEigenpairCountingMeasure_le_of_density_ratio
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hPos : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    (w : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hBound : let W := m+2
      let L := k+1
      let d := finiteRingDensity W L
      ∀ z ∈ U, Real.sqrt (Real.exp (6*(W:ℝ)*((W*L:ℕ):ℝ)*‖z-w‖^2) *
        (d (2*z-w)).toReal*(d w).toReal/(d z).toReal^2-1) ≤ ε) :
    tvDist
      (ProbabilityTheory.cond (orientedRingEigenpairCountingMeasure (m+2) (k+1) left) (U ×ˢ univ))
      ((ProbabilityTheory.cond (expectedSpectrum (matrixLaw (m+2) (k+1))) U).prod
        (orientedRingPointwiseEigenlineKernel m k left w)) ≤ ε :=
  tvDist_cond_ringEigenpairCountingMeasure_le_of_windowBound m k hk left hU hPos w hε
    (fun z hz ↦ (tvDist_orientedRingPointwiseEigenlineKernel_le_density_ratio m k hk left z w).trans
      (hBound z hz))

end NHBandPoisson

