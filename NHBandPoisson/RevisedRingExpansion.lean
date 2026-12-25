module

public import NHBandPoisson.RevisedRingRowBlocks
public import NHBandPoisson.AlignedExpectedCofactor
public import NHBandPoisson.AlignedPrefactorExpansion

/-! Equation (C.5) at the actual aligned Jacobian. The common positive
weight is summed over subsets of transverse coordinates. Keeping the
subsets separate retains their binomial multiplicities automatically. -/

@[expose] public noncomputable section

open Matrix Finset MeasureTheory
open scoped ENNReal

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ}

def forcedWeight (z : ℂ) (s : Finset (Site W (n+1))) :=
  (‖z‖^2)^s.card * survivingWeight s

theorem forcedWeight_nonneg (z : ℂ) (s : Finset (Site W (n+1))) : 0 ≤ forcedWeight z s := by
  have hv : 0 ≤ entryVariance W := by rw [entryVariance_eq_inv_three_width]; positivity
  exact mul_nonneg (pow_nonneg (sq_nonneg _) _)
    (mul_nonneg (mul_nonneg (pow_nonneg hv _) (factorialProduct_pos _).le)
      (factorialProduct_pos _).le)

def profileSum (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) (F : Profile W (n+1) → ℝ) :=
  ∑ s ∈ transverseDiagonalSubsets a, forcedWeight z s * F (alignedProfile μ s z)

variable (hn : 3 ≤ n+1) (a : Fin W) (z : ℂ) {μ : Fin (n+1) → ℝ}
  (hμ : ∀ k, 0<μ k) (hb : μ 0=1)

include hn hμ hb

theorem perturbed_expansion (y : ℝ) :
    determinantMoment (perturbedMoment 0 a z μ y) =
      Complex.ofReal (profileSum a z μ Profile.intensity + y * profileSum a z μ Profile.mark) := by
  rw [forced_expansion _ _ _ _ _ hb,profileSum,profileSum,mul_sum,← sum_add_distrib,
    Complex.ofReal_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [spread_expansion _ _ _ _ _ hμ hb hs,spread_block_moment hn a z hμ hb y hs]
  let f := alignedProfile μ s z
  have he : f.smooth (f.perturbedPoly y) = f.intensity + y*f.mark := by
    rw [Profile.perturbedPoly,map_add,functional_C_mul]
    rfl
  rw [he,forcedWeight]
  push_cast
  dsimp only [f]
  ring

theorem aligned_intensity :
    determinantMoment (alignedScaledRowMoments 0 a z μ) =
      Complex.ofReal (profileSum a z μ Profile.intensity) := by
  have h := perturbed_expansion hn a z hμ hb 0
  have he : perturbedMoment 0 a z μ 0 = alignedScaledRowMoments 0 a z μ := by
    funext r
    ext i j
    simp [perturbedMoment,coordinateMoment,slotVariance]
  simpa only [he,zero_mul,add_zero] using h

theorem aligned_mark :
    ∑ r : Site W (n+1), (alignedAmplitudeScale a μ r.1 : ℂ) *
      determinantMoment (spectralDeletionMoments (alignedScaledRowMoments 0 a z μ) r (0,a)) =
      Complex.ofReal (profileSum a z μ Profile.mark) := by
  have h := perturbed_expansion hn a z hμ hb 1
  unfold perturbedMoment at h
  rw [determinantMoment_spectralPerturbation_eq (alignedScaledRowMoments 0 a z μ) (0,a) (fun r ↦ slotVariance a μ 1 r.1),
    aligned_intensity hn a z hμ hb,one_mul,Complex.ofReal_add] at h
  simpa only [slotVariance,Complex.ofReal_one,mul_one] using add_left_cancel h

theorem jacobian_eq_profileSum :
    expectedInvariantJacobian z (alignedVector a μ) =
      ENNReal.ofReal (profileSum a z μ Profile.intensity / ∏ i, μ i) := by
  rw [expectedInvariantJacobian_eq_alignedMinorExpansion 0 a z μ hμ hb,
    ← determinantMoment_eq_alignedMinorExpansion 0 a z μ hμ hb,aligned_intensity hn a z hμ hb,
    Complex.ofReal_re]

theorem deletion_eq_profileSum :
    let i := ((0,a) : Site W (n+1))
    let x := alignedPinnedParameter 0 a z μ
    ∑ r, alignedAmplitudeScale a μ r.1 *
      (∫ y, ‖(deletedPinnedResidualJacobian i r x y).det‖^2 ∂rowsLaw W (n+1)) =
        profileSum a z μ Profile.mark / ∏ j, μ j := by
  intro i x
  let J := jacobianRowSecondMoment i x
  have hd : alignedColumnFactors a μ i = 1 := by simp [alignedColumnFactors,i,hb]
  have hm (r : Site W (n+1)) :
      (determinantMoment (spectralDeletionMoments (alignedScaledRowMoments 0 a z μ) r i)).re =
        (∏ j, μ j) * ∫ y, ‖(deletedPinnedResidualJacobian i r x y).det‖^2 ∂rowsLaw W (n+1) := by
    have h := integral_deletedPinnedResidualJacobian_eq_determinantMoment i r x
    rw [integral_complex_ofReal] at h
    rw [alignedScaledRowMoments,determinantMoment_spectralDeletion_scaleColumns _ J r i hd,
      norm_prod_alignedColumnFactors_sq _ _ (fun k ↦ (hμ k).le),Complex.re_ofReal_mul]
    exact congrArg ((∏ j, μ j) * ·) (congrArg Complex.re h.symm)
  have hh := congrArg Complex.re (aligned_mark hn a z hμ hb)
  simp only [Complex.ofReal_re,Complex.re_sum,Complex.re_ofReal_mul] at hh
  rw [eq_div_iff (prod_pos (fun j _ ↦ hμ j)).ne',← hh,sum_mul]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [hm]
  ring

end NHBandPoisson.RevisedRing
