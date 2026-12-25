module

public import NHBandPoisson.RelativeSpectralTraceTilt
public import NHBandPoisson.ExponentialTiltVariationMomentRatio

/-! Exact finite spectral densities give a quantitative bound on the total
variation of residual matrix laws at two prescribed eigenvalues. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

set_option maxHeartbeats 5700000 in
theorem tvDist_shifted_spectralMatrixLaw_le_of_density
    (K : Kernel ℂ (BandMatrix W L)) [IsMarkovKernel K] (d : ℂ → ℝ≥0∞)
    (hd : ∀ z, 0 < (d z).toReal)
    (hTilt : ∀ z,
      let ν := shiftedSpectralMatrixLaw K
      Integrable (fun A ↦ Real.exp (spectralTraceTilt W z A)) (ν 0) ∧
      (∫ A, Real.exp (spectralTraceTilt W z A) ∂ν 0) =
        Real.exp (3*(W:ℝ)*((W*L:ℕ):ℝ)*‖z‖^2) * (d z).toReal / (d 0).toReal ∧
      ν z = (ν 0).tilted (spectralTraceTilt W z))
    (z w : ℂ) :
    tvDist (shiftedSpectralMatrixLaw K z) (shiftedSpectralMatrixLaw K w) ≤
      Real.sqrt (Real.exp (6*(W:ℝ)*((W*L:ℕ):ℝ)*‖z-w‖^2) *
        (d (2*z-w)).toReal*(d w).toReal/(d z).toReal^2-1) := by
  let ν := shiftedSpectralMatrixLaw K
  let H := spectralTraceTilt (L := L) W
  let κ := 3*(W:ℝ)*((W*L:ℕ):ℝ)
  let v := z-w
  have h₁ : w+v = z := by dsimp [v]; abel
  have h₂ : w+(v+v) = 2*z-w := by dsimp [v]; ring
  obtain ⟨hI₁,hZ₁,hL⟩ := shifted_spectralMatrixLaw_relative_traceTilt K d hd hTilt w v
  obtain ⟨hI₂,hZ₂,_⟩ := shifted_spectralMatrixLaw_relative_traceTilt K d hd hTilt w (v+v)
  have hH₂ (A : BandMatrix W L) : spectralTraceTilt W (v+v) A = 2*spectralTraceTilt W v A := by
    simp only [spectralTraceTilt_add, Pi.add_apply, two_mul]
  simp only [hH₂,h₁,h₂] at hI₂ hZ₁ hZ₂ hL
  change tvDist (ν z) (ν w) ≤ _
  have hShift : Continuous (fun A : BandMatrix W L ↦ A-w • (1 : BandMatrix W L)) :=
    continuous_id.sub continuous_const
  let _ : IsProbabilityMeasure (ν w) :=
    (Measure.isProbabilityMeasure_map_iff hShift.measurable.aemeasurable).mpr inferInstance
  have hν : ν z = (ν w).tilted (H v) := hL
  rw [hν]
  refine (tvDist_tilted_le_sqrt_exp_moment_ratio (ν w) (f := H v) hI₁ hI₂).trans_eq ?_
  let a := κ*(‖z‖^2-‖w‖^2)
  let b := κ*(‖2*z-w‖^2-‖w‖^2)
  have hZ₁' : (∫ A, Real.exp (H v A) ∂ν w) = Real.exp a*(d z).toReal/(d w).toReal := hZ₁
  have hZ₂' : (∫ A, Real.exp (2*H v A) ∂ν w) =
      Real.exp b*(d (2*z-w)).toReal/(d w).toReal := hZ₂
  rw [hZ₁',hZ₂']
  congr 2
  have hNorm : ‖2*z-w‖^2 + ‖w‖^2 - 2*‖z‖^2 = 2*‖z-w‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hExp : b-2*a = 6*(W:ℝ)*((W*L:ℕ):ℝ)*‖z-w‖^2 := by
    calc
      b-2*a = κ*(‖2*z-w‖^2 + ‖w‖^2 - 2*‖z‖^2) := by dsimp [a,b]; ring
      _ = _ := by rw [hNorm]; dsimp [κ]; ring
  rw [← hExp, Real.exp_sub, ← show Real.exp a ^ 2 = Real.exp (2*a) by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]]
  field_simp [(hd w).ne', (hd z).ne', Real.exp_ne_zero]

theorem tvDist_shifted_ringPointwiseSpectralMatrixKernel_le_density_ratio
    (hW : 0 < W) (hL : 4 ≤ L) (i : Site W L) (z w : ℂ) :
    tvDist (shiftedSpectralMatrixLaw (ringPointwiseSpectralMatrixKernel i) z)
      (shiftedSpectralMatrixLaw (ringPointwiseSpectralMatrixKernel i) w) ≤
      Real.sqrt (Real.exp (6*(W:ℝ)*((W*L:ℕ):ℝ)*‖z-w‖^2) *
        (finiteRingDensity W L (2*z-w)).toReal*(finiteRingDensity W L w).toReal/
          (finiteRingDensity W L z).toReal^2-1) := by
  let _ := isMarkovKernel_ringPointwiseSpectralMatrixKernel hW hL i
  have hd (u : ℂ) : 0 < (finiteRingDensity W L u).toReal := by
    apply ENNReal.toReal_pos _ (finiteRingDensity_ne_top hW (by omega) u)
    rw [← pinnedDiagonalSlicePartition_eq_ringDensity hW hL i]
    exact (ringPinnedDiagonalSlicePartition_pos hW hL i u).ne'
  exact tvDist_shifted_spectralMatrixLaw_le_of_density _ _ hd
    (shifted_ringPointwiseSpectralMatrixKernel_eq_traceTilt hW hL i) z w

theorem tvDist_shifted_openPointwiseSpectralMatrixKernel_le_density_ratio
    (hW : 0 < W) (hL : 0 < L) (i : Site W L) (z w : ℂ) :
    tvDist (shiftedSpectralMatrixLaw (openPointwiseSpectralMatrixKernel i) z)
      (shiftedSpectralMatrixLaw (openPointwiseSpectralMatrixKernel i) w) ≤
      Real.sqrt (Real.exp (6*(W:ℝ)*((W*L:ℕ):ℝ)*‖z-w‖^2) *
        (finiteOpenDensity W L (2*z-w)).toReal*(finiteOpenDensity W L w).toReal/
          (finiteOpenDensity W L z).toReal^2-1) := by
  let _ := isMarkovKernel_openPointwiseSpectralMatrixKernel hW hL i
  have hd (u : ℂ) : 0 < (finiteOpenDensity W L u).toReal :=
    ENNReal.toReal_pos (finiteOpenDensity_pos hW hL u).ne' (finiteOpenDensity_ne_top hW hL u)
  exact tvDist_shifted_spectralMatrixLaw_le_of_density _ _ hd
    (shifted_openPointwiseSpectralMatrixKernel_eq_traceTilt hW hL i) z w

end NHBandPoisson

