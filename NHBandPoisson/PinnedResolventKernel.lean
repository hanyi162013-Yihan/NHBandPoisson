module

public import NHBandPoisson.PinnedResolvent

/-! Uniqueness of the pinned kernel vector for the retained row equations. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The retained row equations determine the vector from its pinned
coordinate when the principal minor is invertible. -/
theorem eq_smul_pinnedRowCandidate_of_retainedEquations (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) (v : BandVector W ℓ)
    (hR : ∀ j : Site W ℓ, j ≠ i → (shiftedBandMatrix A z *ᵥ v) j = 0) :
    v = v i • pinnedRowCandidate A z i := by
  let M := shiftedBandMatrix A z
  let u := v - v i • pinnedRowCandidate A z i
  let x (j : DeletedSite i) := u j.val
  have hu : u i = 0 := by simp [u,Pi.smul_apply,smul_eq_mul]
  have hx : extendAtZero i x = u := extendAtZero_restrict hu
  have hC := shiftedBandMatrix_mulVec_pinnedRowCandidate A z i hB
  have hMu (j : Site W ℓ) (hj : j ≠ i) : (M *ᵥ u) j = 0 := by
    change (M *ᵥ (v - v i • pinnedRowCandidate A z i)) j = 0
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,show M *ᵥ pinnedRowCandidate A z i = _ from hC]
    simp [Pi.single_eq_of_ne hj, show (M *ᵥ v) j = 0 from hR j hj]
  have hBx : principalMinor M i *ᵥ x = 0 := by
    funext j
    rw [principalMinor_mulVec, hx]
    exact hMu j.val j.property
  have hunit : IsUnit (principalMinor M i) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hB)
  have hx₀ : x = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    (by simpa only [Matrix.mulVec_zero] using hBx)
  have hu₀ : u = 0 := by
    rw [← hx, hx₀]
    funext j
    simp [extendAtZero]
  exact sub_eq_zero.mp hu₀

/-- A retained kernel vector with pin value one is the canonical candidate. -/
theorem eq_pinnedRowCandidate_of_retainedEquations (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) (v : BandVector W ℓ)
    (hv : v i = 1) (hR : ∀ j : Site W ℓ, j ≠ i → (shiftedBandMatrix A z *ᵥ v) j = 0) :
    v = pinnedRowCandidate A z i := by
  simpa only [hv,one_smul] using eq_smul_pinnedRowCandidate_of_retainedEquations A z i hB v hR

end NHBandPoisson
