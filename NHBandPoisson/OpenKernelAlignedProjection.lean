module

public import NHBandPoisson.OpenKernelRowMoments
public import NHBandPoisson.AlignedCovariance

/-! Centered covariance, transverse diagonals, and amplitude means for
the aligned open-chain row moments. -/

@[expose] public section

open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem openKernelActive_lengthSq_eq_neighborMass (v : BandVector W ℓ) (r : Site W ℓ) :
    (∑ j : OpenKernelActive r, ‖v j.val‖^2) = openKernelNeighborMass v r.1 := by
  have h := coe_openKernelRawVariance_eq_neighborMass (1 : ℝ≥0) v r
  simpa only [gaussianRowActionVariance,NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_pow,
    NNReal.coe_one,coe_nnnorm,one_mul] using h

/-- Centered covariance of every retained row is scalar variance times
the neighborhood orthogonal projection. The augmented row has zero noise. -/
theorem kernelCofactorRowSecondMoment_projection (z : ℂ) (v : BandVector W ℓ)
    (pin dropped r c d : Site W ℓ) (hS : 0 < openKernelNeighborMass v r.1) :
    kernelCofactorRowSecondMoment z v pin dropped r c d =
      (entryVariance W : ℂ) *
        (if r ≠ dropped ∧ OpenAdjacent r.1 c.1 ∧ OpenAdjacent r.1 d.1 then
          (if c=d then 1 else 0) - conj (v c) * v d / (openKernelNeighborMass v r.1 : ℂ)
          else 0) +
      kernelCofactorRowMean z v pin dropped r c * conj (kernelCofactorRowMean z v pin dropped r d) := by
  have he : ((entryVariance W : ℝ) : ℂ) =
      2 * ((((6 * (W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : ℂ) := by
    simp only [entryVariance,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [he]
  unfold kernelCofactorRowSecondMoment
  simp only [Matrix.of_apply]
  congr 2
  by_cases hr : r=dropped
  · simp [kernelCofactorRowCoeff,hr]
  · by_cases hc : OpenAdjacent r.1 c.1
    · by_cases hd : OpenAdjacent r.1 d.1
      · have hA : 0 < ∑ l : OpenKernelActive r, ‖v l.val‖^2 := by
          rw [openKernelActive_lengthSq_eq_neighborMass]
          exact hS
        have hcc : kernelCofactorRowCoeff v dropped r c =
            gaussianResidualCoefficients (fun l : OpenKernelActive r ↦ v l.val) ⟨c,hc⟩ := by
          funext l
          simp [kernelCofactorRowCoeff,hr,hc]
        have hdd : kernelCofactorRowCoeff v dropped r d =
            gaussianResidualCoefficients (fun l : OpenKernelActive r ↦ v l.val) ⟨d,hd⟩ := by
          funext l
          simp [kernelCofactorRowCoeff,hr,hd]
        rw [hcc,hdd,ite_eq_left ⟨hr,hc,hd⟩]
        rw [sum_gaussianResidualCoefficients_mul_conj (fun l : OpenKernelActive r ↦ v l.val) hA,
          openKernelActive_lengthSq_eq_neighborMass]
        simp
      · simp [kernelCofactorRowCoeff,hr,hc,hd]
    · simp [kernelCofactorRowCoeff,hr,hc]

theorem kernelCofactorRowMean_aligned_transverse_row (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ)
    (pin dropped r c : Site W ℓ) (hr : r ≠ dropped) (ha : r.2 ≠ a) :
    kernelCofactorRowMean z (alignedVector a μ) pin dropped r c = -(if r=c then z else 0) := by
  have hv : alignedVector a μ r = 0 := by simp [alignedVector,ha]
  rw [kernelCofactorRowMean,ite_eq_right hr,hv,mul_zero]
  split
  · simp [gaussianRowLift]
  · rw [zero_sub]

theorem kernelCofactorRowMean_aligned_transverse_column (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ)
    (pin dropped r c : Site W ℓ) (hr : r ≠ dropped) (ha : c.2 ≠ a) :
    kernelCofactorRowMean z (alignedVector a μ) pin dropped r c = -(if r=c then z else 0) := by
  have hv : alignedVector a μ c = 0 := by simp [alignedVector,ha]
  rw [kernelCofactorRowMean,ite_eq_right hr]
  split
  · simp [gaussianRowLift,hv]
  · rw [zero_sub]

/-- A retained covariance has no mixed amplitude-transverse entries.
One of the two mean factors also vanishes there. -/
theorem kernelCofactorRowSecondMoment_aligned_cross_zero (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ)
    (pin dropped r c d : Site W ℓ) (hr : r ≠ dropped)
    (hc : c.2 = a) (hd : d.2 ≠ a)
    (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    kernelCofactorRowSecondMoment z (alignedVector a μ) pin dropped r c d = 0 := by
  rw [kernelCofactorRowSecondMoment_projection z _ _ _ _ _ _ hS]
  have hne : c ≠ d := fun he ↦ hd ((congrArg Prod.snd he).symm.trans hc)
  have hv : alignedVector a μ d = 0 := by simp [alignedVector,hd]
  have hCov :
      (if r ≠ dropped ∧ OpenAdjacent r.1 c.1 ∧ OpenAdjacent r.1 d.1 then
          (if c=d then (1 : ℂ) else 0) -
            conj (alignedVector a μ c) * alignedVector a μ d / (openKernelNeighborMass (alignedVector a μ) r.1 : ℂ)
          else 0) = 0 := by simp [hne,hv]
  rw [hCov,mul_zero,zero_add]
  by_cases ha : r.2 = a
  · have hrd : r ≠ d := fun e ↦ hd ((congrArg Prod.snd e).symm.trans ha)
    rw [kernelCofactorRowMean_aligned_transverse_column _ _ _ _ _ _ _ hr hd,ite_eq_right hrd,neg_zero,
      map_zero,mul_zero]
  · have hrc : r ≠ c := fun e ↦ ha ((congrArg Prod.snd e).trans hc)
    rw [kernelCofactorRowMean_aligned_transverse_row _ _ _ _ _ _ _ hr ha,ite_eq_right hrc,neg_zero,
      zero_mul]

/-- On the transverse columns, the centered covariance is the diagonal
open support mask. Each transverse mean is its forced diagonal. -/
theorem kernelCofactorRowSecondMoment_aligned_transverse (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ)
    (pin dropped r c d : Site W ℓ) (hr : r ≠ dropped) (hc : c.2 ≠ a) (hd : d.2 ≠ a)
    (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    kernelCofactorRowSecondMoment z (alignedVector a μ) pin dropped r c d =
      (if c=d ∧ OpenAdjacent r.1 c.1 then (entryVariance W : ℂ) else 0) +
        (if c=d ∧ r=c then (‖z‖^2 : ℝ) else 0) := by
  rw [kernelCofactorRowSecondMoment_projection z _ _ _ _ _ _ hS,
    kernelCofactorRowMean_aligned_transverse_column _ _ _ _ _ _ _ hr hc,
    kernelCofactorRowMean_aligned_transverse_column _ _ _ _ _ _ _ hr hd]
  have hv : alignedVector a μ d = 0 := by simp [alignedVector,hd]
  by_cases he : c=d
  · subst d
    by_cases h : r=c
    · subst r
      simp [hr,hv,OpenAdjacent,Complex.mul_conj']
    · by_cases ho : OpenAdjacent r.1 c.1 <;> simp [hr,ho,h,hv]
  · have h : ¬(r=c ∧ r=d) := fun h ↦ he (h.1.symm.trans h.2)
    by_cases hrc : r=c <;> by_cases hrd : r=d <;> simp_all

end NHBandPoisson
