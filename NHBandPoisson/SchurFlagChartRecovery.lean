module

public import NHBandPoisson.SchurFlagChartFrame

/-! The lower and complementary frame parameters are exactly the
entries of the normalized affine flag frame. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {k m : ℕ}

theorem flagMatrixInsert_apply_coordinate {I J U : Type*}
    [Fintype U] [DecidableEq I] [DecidableEq J]
    (row : U → I) (col : U → J) (x : U → ℂ)
    (hi : Function.Injective (fun u ↦ (row u,col u))) (u : U) :
    flagMatrixInsert row col x (row u) (col u) = x u := by
  classical
  simp only [flagMatrixInsert,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply,Matrix.smul_apply]
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hv
    have hn : ¬ (row v = row u ∧ col v = col u) :=
      fun ⟨hr,hc⟩ ↦ hv (hi (Prod.ext hr hc))
    rw [Matrix.single_apply_of_ne _ _ _ _ _ hn,smul_zero]
  · simp

theorem flagMatrixInsert_apply_outside {I J U : Type*}
    [Fintype U] [DecidableEq I] [DecidableEq J]
    (row : U → I) (col : U → J) (x : U → ℂ)
    (i : I) (j : J) (h : ∀ u, ¬ (row u = i ∧ col u = j)) :
    flagMatrixInsert row col x i j = 0 := by
  simp only [flagMatrixInsert,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply,Matrix.smul_apply]
  apply Finset.sum_eq_zero
  intro u _
  rw [Matrix.single_apply_of_ne _ _ _ _ _ (h u),smul_zero]

theorem flagLowerPair_injective (k : ℕ) :
    Function.Injective (fun u : FlagLowerEntry k ↦ (u.2.val,u.1)) := by
  intro u v h
  rcases u with ⟨j,i,hi⟩
  rcases v with ⟨l,r,hr⟩
  have hcol : j = l := congrArg Prod.snd h
  have hrow : i = r := congrArg Prod.fst h
  subst l
  subst r
  rfl

private theorem flagUpperPair_injective (k : ℕ) :
    Function.Injective (fun u : FlagUpperEntry k ↦ (u.2.val,u.1)) := by
  intro u v h
  rcases u with ⟨j,i,hi⟩
  rcases v with ⟨l,r,hr⟩
  have hcol : j = l := congrArg Prod.snd h
  have hrow : i = r := congrArg Prod.fst h
  subst l
  subst r
  rfl

@[simp] theorem schurFlagLowerDirection_apply_lower (x : SchurFlagChartCoordinates k m)
    (u : FlagLowerEntry k) :
    schurFlagLowerDirection k m x u.2.val u.1 = x (.inl (.inl u)) :=
  flagMatrixInsert_apply_coordinate _ _ _ (flagLowerPair_injective k) u

theorem schurFlagLowerDirection_apply_of_le (x : SchurFlagChartCoordinates k m)
    {i j : Fin k} (h : i ≤ j) :
    schurFlagLowerDirection k m x i j = 0 := by
  apply flagMatrixInsert_apply_outside
  intro u hEq
  obtain ⟨hi,hj⟩ := hEq
  exact (not_lt_of_ge (hi.trans_le (h.trans_eq hj.symm))) u.2.property

@[simp] theorem schurFlagUpperDirection_apply_upper (x : SchurFlagChartCoordinates k m)
    (u : FlagUpperEntry k) :
    schurFlagUpperDirection k m x u.2.val u.1 = x (.inr u) :=
  flagMatrixInsert_apply_coordinate _ _ _ (flagUpperPair_injective k) u

theorem schurFlagUpperDirection_isUpperTriangular (x : SchurFlagChartCoordinates k m) :
    (schurFlagUpperDirection k m x).IsUpperTriangular := by
  intro i j h
  apply flagMatrixInsert_apply_outside
  intro u hEq
  obtain ⟨hi,hj⟩ := hEq
  exact (not_le_of_gt (hj.trans_lt (h.trans_eq hi.symm))) u.2.property

@[simp] theorem schurFlagComplementDirection_apply (x : SchurFlagChartCoordinates k m)
    (i : Fin m) (j : Fin k) :
    schurFlagComplementDirection k m x i j = x (.inl (.inr (j,i))) :=
  flagMatrixInsert_apply_coordinate _ _ _ (Equiv.prodComm (Fin k) (Fin m)).injective (j,i)

theorem schurFlagLowerDirection_readout (B : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin m) (Fin k) ℂ)
    (hB : ∀ i j, i ≤ j → B i j = 0) :
    schurFlagLowerDirection k m (schurFlagResidualReadout k m (B,Y)) = B := by
  ext i j
  by_cases hij : i ≤ j
  · rw [schurFlagLowerDirection_apply_of_le _ hij,hB i j hij]
  · let u : FlagLowerEntry k := ⟨j,i,lt_of_not_ge hij⟩
    change schurFlagLowerDirection k m (schurFlagResidualReadout k m (B,Y)) u.2.val u.1 = _
    rw [schurFlagLowerDirection_apply_lower]
    rfl

theorem schurFlagUpperDirection_readout (T : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin m) (Fin k) ℂ)
    (hT : T.IsUpperTriangular) :
    schurFlagUpperDirection k m (schurFlagResidualReadout k m (T,Y)) = T := by
  ext i j
  by_cases hij : i ≤ j
  · let u : FlagUpperEntry k := ⟨j,i,hij⟩
    change schurFlagUpperDirection k m (schurFlagResidualReadout k m (T,Y)) u.2.val u.1 = _
    rw [schurFlagUpperDirection_apply_upper]
    rfl
  · have h := schurFlagUpperDirection_isUpperTriangular (schurFlagResidualReadout k m (T,Y))
    rw [h (lt_of_not_ge hij),hT (lt_of_not_ge hij)]

@[simp] theorem schurFlagComplementDirection_readout
    (B : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin m) (Fin k) ℂ) :
    schurFlagComplementDirection k m (schurFlagResidualReadout k m (B,Y)) = Y := by
  ext i j
  rw [schurFlagComplementDirection_apply]
  rfl

/-- Every frame with unit lower-triangular top block belongs to the
affine flag chart. -/
theorem schurFlagLocalFrame_readout (B : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin m) (Fin k) ℂ)
    (hB : ∀ i j, i ≤ j → B i j = 0) :
    schurFlagLocalFrame (schurFlagResidualReadout k m (B,Y)) = Matrix.fromRows (1+B) Y := by
  simp only [schurFlagLocalFrame,schurFlagLowerDirection_readout _ _ hB,
    schurFlagComplementDirection_readout]

end NHBandPoisson
