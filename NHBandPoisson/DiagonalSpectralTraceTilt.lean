module

public import NHBandPoisson.PointwiseSpectralKernelShift

/-! Changing the prescribed eigenvalue in the diagonal chart changes
the density by an exponential weight of the shifted matrix trace. -/

@[expose] public noncomputable section

open scoped BigOperators ENNReal NNReal Matrix ComplexConjugate

namespace NHBandPoisson

variable {W L : ℕ}

def spectralTraceTilt (W : ℕ) (z : ℂ) (A : BandMatrix W L) : ℝ :=
  -6*(W:ℝ)*(z*conj A.trace).re

theorem continuous_spectralTraceTilt (W : ℕ) (z : ℂ) :
    Continuous (spectralTraceTilt (L := L) W z) := by
  unfold spectralTraceTilt Matrix.trace Matrix.diag
  fun_prop

theorem entryDensity_add_eq_spectralTraceTilt (hW : 0 < W) (z x : ℂ) :
    entryDensity W (z+x) = entryDensity W x *
      ENNReal.ofReal (Real.exp (-3*(W:ℝ)*‖z‖^2-6*(W:ℝ)*(z*conj x).re)) := by
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hEntry (w : ℂ) : entryDensity W w = circularGaussianDensity σ w := by
    unfold entryDensity circularGaussianDensity σ
    rw [mul_comm]
  simp only [hEntry,circularGaussianDensity_eq_ofReal hσ]
  rw [← ENNReal.ofReal_mul (circularGaussianDensityReal_nonneg _ _)]
  congr 1
  unfold circularGaussianDensityReal
  have hNorm : ‖z+x‖^2 = ‖z‖^2+‖x‖^2+2*(z*conj x).re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_add]
  have hRec : (2*(σ:ℝ))⁻¹ = 3*(W:ℝ) := by
    have hW' : (W:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
    simp only [σ,NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_ofNat]
    field_simp [hW']
    ring
  have hExp : -‖z+x‖^2/(2*(σ:ℝ)) =
      -‖x‖^2/(2*(σ:ℝ))+(-3*(W:ℝ)*‖z‖^2-6*(W:ℝ)*(z*conj x).re) := by
    rw [hNorm]
    simp only [div_eq_mul_inv,hRec]
    ring
  rw [hExp,Real.exp_add,← mul_assoc]

theorem diagonalDensity_add_eq_spectralTraceTilt (hW : 0 < W) (z : ℂ) (x : BandVector W L) :
    diagonalDensity W L (fun j ↦ z+x j) = diagonalDensity W L x *
      ENNReal.ofReal (Real.exp (-3*(W:ℝ)*((W*L:ℕ):ℝ)*‖z‖^2-
        6*(W:ℝ)*(z*conj (∑ j, x j)).re)) := by
  unfold diagonalDensity
  simp_rw [entryDensity_add_eq_spectralTraceTilt hW]
  rw [Finset.prod_mul_distrib,← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),
    ← Real.exp_sum]
  congr 3
  have hN : Fintype.card (Site W L) = W*L := by simp [Site, Nat.mul_comm]
  have hTrace : (∑ j : Site W L, (z*conj (x j)).re) = (z*conj (∑ j, x j)).re := by
    rw [map_sum, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul,
    ← Finset.mul_sum,hTrace]
  ring

set_option maxHeartbeats 4100000 in
theorem pinnedDiagonalSliceDensity_eq_spectralTraceTilt (hW : 0 < W)
    (O : (OffDiagonalEntry W L → ℂ) → BandMatrix W L) (i : Site W L)
    (hDiag : ∀ b j, O b j j = 0) (z : ℂ) (p : PinnedDiagonalSample i) :
    pinnedDiagonalSliceDensity O i (z,p) =
      ENNReal.ofReal (Real.exp (-3*(W:ℝ)*((W*L:ℕ):ℝ)*‖z‖^2)) *
        (pinnedDiagonalSliceDensity O i (0,p) *
          ENNReal.ofReal (Real.exp (spectralTraceTilt W z (pinnedDiagonalFiberMatrix O i (0,p))))) := by
  let x := pinnedDiagonal (O p.2) i (pinnedDiagonalSpectralParameter i (0,p))
  have hShift : pinnedDiagonal (O p.2) i (pinnedDiagonalSpectralParameter i (z,p)) =
      fun j ↦ z+x j := by
    funext j
    unfold x
    rw [pinnedDiagonal_at_spectralSample,pinnedDiagonal_at_spectralSample]
    ring
  have hTrace : (pinnedDiagonalFiberMatrix O i (0,p)).trace = ∑ j, x j := by
    change (∑ j, (O p.2+Matrix.diagonal x) j j) = _
    simp only [Matrix.add_apply,hDiag,zero_add,Matrix.diagonal_apply_eq]
  rw [pinnedDiagonalSliceDensity_eq_factor,pinnedDiagonalSliceDensity_eq_factor,hShift,
    diagonalDensity_add_eq_spectralTraceTilt hW,spectralTraceTilt,hTrace]
  let c := -3*(W:ℝ)*((W*L:ℕ):ℝ)*‖z‖^2
  let t := 6*(W:ℝ)*(z*conj (∑ j, x j)).re
  have hNeg : -6*(W:ℝ)*(z*conj (∑ j, x j)).re = -t := by
    dsimp [t]
    ring
  rw [hNeg]
  change pinnedDiagonalSliceJacobianFactor O i p * (diagonalDensity W L x *
    ENNReal.ofReal (Real.exp (c-t))) = ENNReal.ofReal (Real.exp c) *
    (pinnedDiagonalSliceJacobianFactor O i p * diagonalDensity W L x *
      ENNReal.ofReal (Real.exp (-t)))
  rw [sub_eq_add_neg,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  ac_rfl

end NHBandPoisson
