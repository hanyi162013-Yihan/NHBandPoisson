module

public import NHBandPoisson.CyclicWitness
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The Schur complement in the pin coordinate. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The shifted matrix whose inverse is the Green function. -/
def shiftedBandMatrix (A : BandMatrix W ℓ) (z : ℂ) : BandMatrix W ℓ := A - z • 1

/-- The candidate kernel vector with its pin coordinate set to one. -/
noncomputable def pinnedRowCandidate (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) : BandVector W ℓ :=
  let M := shiftedBandMatrix A z
  let B := principalMinor M i
  let c : DeletedSite i → ℂ := fun j ↦ M j.val i
  Pi.single i 1 + extendAtZero i (-(B⁻¹ *ᵥ c))

@[simp] theorem pinnedRowCandidate_at_pin (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    pinnedRowCandidate A z i i = 1 :=
  by simp [pinnedRowCandidate]

/-- The residual of the row equation for the candidate vector at the pin. -/
noncomputable def pinnedRowResidual (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) : ℂ :=
  (shiftedBandMatrix A z *ᵥ pinnedRowCandidate A z i) i

theorem pinnedRowResidual_eq_action_sub (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    pinnedRowResidual A z i = (A *ᵥ pinnedRowCandidate A z i) i - z := by
  simp [pinnedRowResidual, shiftedBandMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- The candidate solves all shifted row equations except possibly the pin. -/
theorem shiftedBandMatrix_mulVec_pinnedRowCandidate (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) :
    shiftedBandMatrix A z *ᵥ pinnedRowCandidate A z i = Pi.single i (pinnedRowResidual A z i) := by
  let M := shiftedBandMatrix A z
  let B := principalMinor M i
  let c : DeletedSite i → ℂ := fun j ↦ M j.val i
  have hsolve : B *ᵥ (-(B⁻¹ *ᵥ c)) = -c := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
      Matrix.one_mulVec]
  funext j
  by_cases hj : j = i
  · subst j
    simp [pinnedRowResidual]
  · have h : (M *ᵥ extendAtZero i (-(B⁻¹ *ᵥ c))) j = -M j i :=
      (principalMinor_mulVec M i _ ⟨j,hj⟩).symm.trans (congrFun hsolve ⟨j,hj⟩)
    change (M *ᵥ (Pi.single i 1 + extendAtZero i (-(B⁻¹ *ᵥ c)))) j = _
    rw [Matrix.mulVec_add, Matrix.mulVec_single_one]
    simp only [Pi.add_apply, Matrix.col_apply, h, add_neg_cancel, Pi.single_eq_of_ne hj]

/-- The pinned candidate depends only on the exterior of the chosen row. -/
theorem pinnedRowCandidate_eq_of_exterior_eq {A B : BandMatrix W ℓ} (z : ℂ) (i : Site W ℓ)
    (h : ∀ j, j ≠ i → ∀ k, A j k = B j k) : pinnedRowCandidate A z i = pinnedRowCandidate B z i := by
  have hM (j : DeletedSite i) (k : Site W ℓ) :
      shiftedBandMatrix A z j.val k = shiftedBandMatrix B z j.val k := by
    simp only [shiftedBandMatrix, Matrix.sub_apply, h j.val j.property k]
  have hB : principalMinor (shiftedBandMatrix A z) i = principalMinor (shiftedBandMatrix B z) i := by
    ext j k
    exact hM j k.val
  have hcol : (fun j : DeletedSite i ↦ shiftedBandMatrix A z j.val i) =
      fun j : DeletedSite i ↦ shiftedBandMatrix B z j.val i := funext fun j ↦ hM j i
  dsimp only [pinnedRowCandidate]
  rw [hB, hcol]

/-- A nonzero pinned row residual makes the full shifted matrix invertible
whenever its pinned principal minor is invertible. -/
theorem shiftedBandMatrix_det_ne_zero_of_pinnedResidual (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) (hF : pinnedRowResidual A z i ≠ 0) :
    (shiftedBandMatrix A z).det ≠ 0 := by
  let M := shiftedBandMatrix A z
  let B := principalMinor M i
  let v := pinnedRowCandidate A z i
  let F := pinnedRowResidual A z i
  have hv : M *ᵥ v = Pi.single i F := shiftedBandMatrix_mulVec_pinnedRowCandidate A z i hB
  have hBunit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB)
  have hk (x : BandVector W ℓ) (hx : M *ᵥ x = 0) : x = 0 := by
    let u := x - x i • v
    have hui : u i = 0 := by simp [u, v]
    let w : DeletedSite i → ℂ := fun j ↦ u j.val
    have hw : extendAtZero i w = u := extendAtZero_restrict hui
    have hMu : M *ᵥ u = -(x i • Pi.single i F) := by
      unfold u
      rw [Matrix.mulVec_sub, hx, Matrix.mulVec_smul, hv, zero_sub]
    have hBw : B *ᵥ w = 0 := by
      funext j
      change (B *ᵥ w) j = 0
      rw [show (B *ᵥ w) j = (M *ᵥ extendAtZero i w) j.val from principalMinor_mulVec _ _ _ _,
        hw, hMu]
      simp [Pi.single_eq_of_ne j.property]
    have hw₀ : w = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hBunit)
      (by simpa only [Matrix.mulVec_zero] using hBw)
    have hu₀ : u = 0 := by
      rw [← hw, hw₀]
      funext j
      simp [extendAtZero]
    have hx' : x = x i • v := sub_eq_zero.mp hu₀
    have hpin : x i * F = 0 := by
      have he : M *ᵥ (x i • v) = 0 := by rw [← hx', hx]
      rw [Matrix.mulVec_smul, hv] at he
      simpa using congrFun he i
    have hxi : x i = 0 := (mul_eq_zero.mp hpin).resolve_right hF
    simpa [hxi] using hx'
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det M).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  apply sub_eq_zero.mp
  exact hk (x - y) (by rw [Matrix.mulVec_sub, he, sub_self])

theorem pinnedRowCandidate_eq_residual_smul_resolventColumn (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0)
    (hM : (shiftedBandMatrix A z).det ≠ 0) :
    pinnedRowCandidate A z i =
      pinnedRowResidual A z i • (shiftedBandMatrix A z)⁻¹.col i := by
  let M := shiftedBandMatrix A z
  have h := congrArg (fun v ↦ M⁻¹ *ᵥ v) (shiftedBandMatrix_mulVec_pinnedRowCandidate A z i hB)
  change M⁻¹ *ᵥ M *ᵥ pinnedRowCandidate A z i = M⁻¹ *ᵥ Pi.single i (pinnedRowResidual A z i) at h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), Matrix.one_mulVec,
    Matrix.mulVec_single] at h
  funext j
  have hj := congrFun h j
  change pinnedRowCandidate A z i j = M⁻¹ j i * pinnedRowResidual A z i at hj
  change pinnedRowCandidate A z i j = pinnedRowResidual A z i * M⁻¹ j i
  rw [mul_comm]
  exact hj

/-- Column form of the pinned Schur-complement identity in (3.3). -/
theorem resolventColumn_eq_inv_residual_smul_candidate (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0)
    (hM : (shiftedBandMatrix A z).det ≠ 0) :
    (shiftedBandMatrix A z)⁻¹.col i =
      (pinnedRowResidual A z i)⁻¹ • pinnedRowCandidate A z i := by
  have h := pinnedRowCandidate_eq_residual_smul_resolventColumn A z i hB hM
  have hv : pinnedRowResidual A z i ≠ 0 := by
    intro hz
    have hi := congrFun h i
    simp [hz] at hi
  rw [h, smul_smul, inv_mul_cancel₀ hv, one_smul]

/-- The scalar pinned resolvent has the reciprocal row residual. -/
theorem resolventDiag_eq_inv_residual (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0)
    (hM : (shiftedBandMatrix A z).det ≠ 0) :
    (shiftedBandMatrix A z)⁻¹ i i = (pinnedRowResidual A z i)⁻¹ := by
  have h := congrFun (resolventColumn_eq_inv_residual_smul_candidate A z i hB hM) i
  simpa [Matrix.col_apply] using h

end NHBandPoisson
