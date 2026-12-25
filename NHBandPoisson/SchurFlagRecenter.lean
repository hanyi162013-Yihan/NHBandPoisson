module

public import NHBandPoisson.SchurFlagChartRecovery

/-! The coordinate change from an affine chart to the chart centered at
one of its frames has determinant one. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k m : ℕ}

/-- The linear change of the frame variations under
`[I+B,0;Y,I]⁻¹`. The Schur-matrix variation stays in the upper coordinates. -/
def schurFlagRecenterAction (Q : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin m) (Fin k) ℂ) :
    SchurFlagChartCoordinates k m →ₗ[ℂ] SchurFlagChartCoordinates k m :=
  let L := (mulLeftLinearMap (Fin k) ℂ Q).comp (schurFlagLowerDirection k m)
  (schurFlagResidualReadout k m).comp ((L + schurFlagUpperDirection k m).prod
    (schurFlagComplementDirection k m - (mulLeftLinearMap (Fin k) ℂ Y).comp L))

theorem schurFlagRecenterAction_apply
    (Q : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin m) (Fin k) ℂ)
    (u : SchurFlagChartCoordinates k m) :
    schurFlagRecenterAction Q Y u =
      schurFlagResidualReadout k m
        (Q * schurFlagLowerDirection k m u + schurFlagUpperDirection k m u,
          schurFlagComplementDirection k m u - Y * (Q * schurFlagLowerDirection k m u)) := rfl

private def schurFlagRecenterLowerMatrix (Q : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (FlagLowerEntry k) (FlagLowerEntry k) ℂ :=
  .of fun i j ↦ if j.1 = i.1 then Q i.2.val j.2.val else 0

private theorem det_schurFlagRecenterLowerMatrix (Q : Matrix (Fin k) (Fin k) ℂ)
    (hQ : Qᵀ.IsUpperTriangular) (hDiag : ∀ i, Q i i = 1) :
    (schurFlagRecenterLowerMatrix Q).det = 1 := by
  classical
  let b (p : FlagLowerEntry k) : (Fin k)ᵒᵈ := OrderDual.toDual p.2.val
  have hTri : (schurFlagRecenterLowerMatrix Q).BlockTriangular b := by
    intro p q hpq
    change p.2.val < q.2.val at hpq
    have h0 : Q p.2.val q.2.val = 0 := hQ hpq
    simp [schurFlagRecenterLowerMatrix,h0]
  rw [hTri.det_fintype]
  apply Finset.prod_eq_one
  intro r _
  have he : (schurFlagRecenterLowerMatrix Q).toSquareBlock b r = 1 := by
    ext i j
    have hrow : i.val.2.val = j.val.2.val := i.property.trans j.property.symm
    by_cases h : i = j
    · subst j
      simp [Matrix.toSquareBlock,Matrix.toSquareBlockProp,Matrix.toBlock,schurFlagRecenterLowerMatrix,hDiag]
    · have hcol : j.val.1 ≠ i.val.1 := by
        intro hh
        apply h
        apply Subtype.ext
        exact flagLowerPair_injective k (Prod.ext hrow hh.symm)
      simp [Matrix.toSquareBlock,Matrix.toSquareBlockProp,Matrix.toBlock,schurFlagRecenterLowerMatrix,hcol,h]
  rw [he,Matrix.det_one]

private theorem schurFlagRecenterLower_mul_strictLower
    (Q : Matrix (Fin k) (Fin k) ℂ) (hQ : Qᵀ.IsUpperTriangular)
    (B : Matrix (Fin k) (Fin k) ℂ) (hB : ∀ i j, i ≤ j → B i j = 0)
    {i j : Fin k} (h : i ≤ j) :
    (Q * B) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : i < a
  · rw [show Q i a = 0 from hQ ha,zero_mul]
  · rw [hB a j ((le_of_not_gt ha).trans h),mul_zero]

theorem schurFlagRecenterAction_lower
    (Q : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin m) (Fin k) ℂ)
    (hQ : Qᵀ.IsUpperTriangular) (u : SchurFlagChartCoordinates k m) :
    schurFlagLowerDirection k m (schurFlagRecenterAction Q Y u) =
      Q * schurFlagLowerDirection k m u := by
  rw [schurFlagRecenterAction_apply]
  ext i j
  by_cases hij : i ≤ j
  · rw [schurFlagLowerDirection_apply_of_le _ hij,schurFlagRecenterLower_mul_strictLower
      Q hQ _ (fun _ _ ↦ schurFlagLowerDirection_apply_of_le u) hij]
  · let a : FlagLowerEntry k := ⟨j,i,lt_of_not_ge hij⟩
    change schurFlagLowerDirection k m _ a.2.val a.1 = _
    rw [schurFlagLowerDirection_apply_lower]
    change (Q * schurFlagLowerDirection k m u + schurFlagUpperDirection k m u) i j = _
    rw [Matrix.add_apply,schurFlagUpperDirection_isUpperTriangular u (lt_of_not_ge hij),add_zero]

theorem schurFlagRecenterAction_complement
    (Q : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin m) (Fin k) ℂ)
    (u : SchurFlagChartCoordinates k m) :
    schurFlagComplementDirection k m (schurFlagRecenterAction Q Y u) =
      schurFlagComplementDirection k m u - Y * (Q * schurFlagLowerDirection k m u) := by
  rw [schurFlagRecenterAction_apply,schurFlagComplementDirection_readout]

theorem schurFlagRecenterAction_upper
    (Q : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin m) (Fin k) ℂ)
    (hQ : Qᵀ.IsUpperTriangular) (u : SchurFlagChartCoordinates k m) :
    schurFlagUpperDirection k m (schurFlagRecenterAction Q Y u) = schurFlagUpperDirection k m u := by
  rw [schurFlagRecenterAction_apply]
  ext i j
  by_cases hij : i ≤ j
  · let a : FlagUpperEntry k := ⟨j,i,hij⟩
    change schurFlagUpperDirection k m _ a.2.val a.1 = _
    rw [schurFlagUpperDirection_apply_upper]
    change (Q * schurFlagLowerDirection k m u + schurFlagUpperDirection k m u) i j = _
    rw [Matrix.add_apply,schurFlagRecenterLower_mul_strictLower Q hQ _
      (fun _ _ ↦ schurFlagLowerDirection_apply_of_le u) hij,zero_add]
  · rw [schurFlagUpperDirection_isUpperTriangular _ (lt_of_not_ge hij),
      schurFlagUpperDirection_isUpperTriangular _ (lt_of_not_ge hij)]

set_option maxHeartbeats 2000000 in
theorem det_schurFlagRecenterAction
    (Q : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin m) (Fin k) ℂ)
    (hQ : Qᵀ.IsUpperTriangular) (hDiag : ∀ i, Q i i = 1) :
    LinearMap.det (schurFlagRecenterAction Q Y) = 1 := by
  let J := LinearMap.toMatrix' (schurFlagRecenterAction Q Y)
  let H := J.submatrix (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inl)
  have hJ : J = Matrix.fromBlocks (Matrix.fromBlocks (schurFlagRecenterLowerMatrix Q) 0 H 1) 0 0 1 := by
    have he (i j : SchurFlagChartIndex k m) :
        J i j = schurFlagRecenterAction Q Y (Pi.single j 1) i := LinearMap.toMatrix'_apply _ _ _
    ext ((i | i) | i) ((j | j) | j)
    · rw [he,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₁]
      rw [← schurFlagLowerDirection_apply_lower (schurFlagRecenterAction Q Y _) i,
        schurFlagRecenterAction_lower Q Y hQ,schurFlagLowerDirection_single_lower]
      by_cases h : j.1 = i.1 <;> simp [h,schurFlagRecenterLowerMatrix,Ne.symm]
    · rw [he,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂]
      rw [← schurFlagLowerDirection_apply_lower (schurFlagRecenterAction Q Y _) i,
        schurFlagRecenterAction_lower Q Y hQ,schurFlagLowerDirection_single_complement,
        Matrix.mul_zero,Matrix.zero_apply,Matrix.zero_apply]
    · rw [he,Matrix.fromBlocks_apply₁₂]
      rw [← schurFlagLowerDirection_apply_lower (schurFlagRecenterAction Q Y _) i,
        schurFlagRecenterAction_lower Q Y hQ,schurFlagLowerDirection_single_upper,
        Matrix.mul_zero,Matrix.zero_apply,Matrix.zero_apply]
    · rfl
    · rw [he,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂]
      rw [← schurFlagComplementDirection_apply (schurFlagRecenterAction Q Y _) i.2 i.1,
        schurFlagRecenterAction_complement,schurFlagComplementDirection_single_complement,
        schurFlagLowerDirection_single_complement,Matrix.mul_zero,Matrix.mul_zero,sub_zero]
      simp [Matrix.single_apply,Matrix.one_apply,Prod.ext_iff,eq_comm, and_comm]
    · rw [he,Matrix.fromBlocks_apply₁₂]
      rw [← schurFlagComplementDirection_apply (schurFlagRecenterAction Q Y _) i.2 i.1,
        schurFlagRecenterAction_complement,schurFlagComplementDirection_single_upper,
        schurFlagLowerDirection_single_upper,Matrix.mul_zero,Matrix.mul_zero,sub_zero]
      rfl
    · rw [he,Matrix.fromBlocks_apply₂₁]
      rw [← schurFlagUpperDirection_apply_upper (schurFlagRecenterAction Q Y _) i,
        schurFlagRecenterAction_upper Q Y hQ,schurFlagUpperDirection_single_lower]
      rfl
    · rw [he,Matrix.fromBlocks_apply₂₁]
      rw [← schurFlagUpperDirection_apply_upper (schurFlagRecenterAction Q Y _) i,
        schurFlagRecenterAction_upper Q Y hQ,schurFlagUpperDirection_single_complement]
      rfl
    · rw [he,Matrix.fromBlocks_apply₂₂,
        ← schurFlagUpperDirection_apply_upper (schurFlagRecenterAction Q Y _) i,
        schurFlagRecenterAction_upper Q Y hQ,schurFlagUpperDirection_apply_upper]
      rw [Matrix.one_apply]
      by_cases h : i = j
      · subst j
        simp
      · simp [h]
  rw [← LinearMap.det_toMatrix', show LinearMap.toMatrix' (schurFlagRecenterAction Q Y) = J from rfl,
    hJ,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fromBlocks_zero₁₂,
    det_schurFlagRecenterLowerMatrix Q hQ hDiag,Matrix.det_one,Matrix.det_one,mul_one,mul_one]

end NHBandPoisson
