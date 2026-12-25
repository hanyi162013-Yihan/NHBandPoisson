module

public import NHBandPoisson.BoxResolventMoments
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Determinant factorization for the scalar spectral chart at a pinned row. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Expanding along the pin column isolates its principal minor. -/
theorem det_updateCol_pin_basis (A : BandMatrix W ℓ) (i : Site W ℓ) (a : ℂ) :
    (A.updateCol i (Pi.single i a)).det = a * (principalMinor A i).det := by
  let T := A.updateCol i (Pi.single i a)
  have h : ∀ j : Site W ℓ, j ≠ i → ∀ k : Site W ℓ, k = i → T j k = 0 := by
    intro j hj k hk
    subst k
    simp [T, Pi.single_eq_of_ne hj]
  have ht := T.twoBlockTriangular_det (fun j ↦ j = i) h
  have h₂ : T.toSquareBlockProp (fun j ↦ j ≠ i) = principalMinor A i := by
    ext j k
    change T j.val k.val = A j.val k.val
    simp [T, k.property]
  rw [ht]
  apply congrArg₂ (· * ·)
  · exact (Matrix.det_toSquareBlock_id T i).trans (by simp [T])
  · exact congrArg Matrix.det h₂

/-- The diagonal cofactor is exactly the one-site principal minor determinant. -/
theorem adjugate_diag_eq_principalMinor_det (A : BandMatrix W ℓ) (i : Site W ℓ) :
    A.adjugate i i = (principalMinor A i).det := by
  rw [Matrix.adjugate_apply, ← Matrix.det_transpose, ← Matrix.updateCol_transpose,
    det_updateCol_pin_basis, one_mul]
  exact Matrix.det_transpose (principalMinor A i)

/-- The full shifted determinant is the pinned minor determinant times
the scalar row residual, with the same phase convention as `X-zI`. -/
theorem det_shiftedBandMatrix_eq_residual_mul_minor (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) :
    (shiftedBandMatrix A z).det =
      pinnedRowResidual A z i * (principalMinor (shiftedBandMatrix A z) i).det := by
  let M := shiftedBandMatrix A z
  let v := pinnedRowCandidate A z i
  let f := pinnedRowResidual A z i
  have hVec : M *ᵥ v = Pi.single i f := shiftedBandMatrix_mulVec_pinnedRowCandidate A z i hB
  have hcol : (fun j ↦ ∑ k, v k • M j k) = Pi.single i f := by
    rw [← hVec]
    ext j
    simp only [Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]
  have h := Matrix.det_updateCol_sum M i v
  rw [hcol, det_updateCol_pin_basis, show v i = 1 from pinnedRowCandidate_at_pin A z i,
    one_smul] at h
  exact h.symm

/-- Vary only the entry at the pin. -/
noncomputable def addPinDiagonal (A : BandMatrix W ℓ) (i : Site W ℓ) (d : ℂ) : BandMatrix W ℓ :=
  A + Matrix.single i i d

theorem continuous_addPinDiagonal (A : BandMatrix W ℓ) (i : Site W ℓ) :
    Continuous (addPinDiagonal A i) := by
  apply continuous_matrix
  intro j k
  by_cases h : i = j ∧ i = k
  · obtain ⟨rfl, rfl⟩ := h
    simp only [addPinDiagonal, Matrix.add_apply, Matrix.single_apply_same]
    exact continuous_const.add continuous_id
  · simp only [addPinDiagonal, Matrix.add_apply, Matrix.single_apply_of_ne _ _ _ _ _ h, add_zero]
    exact continuous_const

theorem pinnedRowCandidate_addPinDiagonal (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) (d : ℂ) :
    pinnedRowCandidate (addPinDiagonal A i d) z i = pinnedRowCandidate A z i := by
  apply pinnedRowCandidate_eq_of_exterior_eq
  intro j hj k
  simp [addPinDiagonal, Matrix.single_apply_of_row_ne hj.symm]

theorem principalMinor_shifted_addPinDiagonal (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) (d : ℂ) :
    principalMinor (shiftedBandMatrix (addPinDiagonal A i d) z) i =
      principalMinor (shiftedBandMatrix A z) i := by
  ext j k
  simp [principalMinor, shiftedBandMatrix, addPinDiagonal, Matrix.single_apply_of_row_ne j.property.symm]

theorem pinnedRowResidual_addPinDiagonal (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) (d : ℂ) :
    pinnedRowResidual (addPinDiagonal A i d) z i = d + pinnedRowResidual A z i := by
  rw [pinnedRowResidual_eq_action_sub, pinnedRowCandidate_addPinDiagonal, pinnedRowResidual_eq_action_sub,
    addPinDiagonal, Matrix.add_mulVec, Matrix.single_mulVec_eq]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, pinnedRowCandidate_at_pin, mul_one]
  ring

/-- The diagonal increment for which the given spectral point becomes an eigenvalue. -/
noncomputable def pinDiagonalChart (A : BandMatrix W ℓ) (i : Site W ℓ) (z : ℂ) : ℂ :=
  -pinnedRowResidual A z i

theorem det_shifted_addPinDiagonal_eq_chart (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) (d : ℂ)
    (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) :
    (shiftedBandMatrix (addPinDiagonal A i d) z).det =
      (d - pinDiagonalChart A i z) * (principalMinor (shiftedBandMatrix A z) i).det := by
  have hB' : (principalMinor (shiftedBandMatrix (addPinDiagonal A i d) z) i).det ≠ 0 := by
    rwa [principalMinor_shifted_addPinDiagonal]
  rw [det_shiftedBandMatrix_eq_residual_mul_minor _ _ _ hB', principalMinor_shifted_addPinDiagonal,
    pinnedRowResidual_addPinDiagonal, pinDiagonalChart, sub_neg_eq_add]

end NHBandPoisson
