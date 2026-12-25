module

public import NHBandPoisson.SchurFlagJacobian
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Normed

/-! The lower-triangular frame, complementary frame and upper-triangular
Schur coordinates in the chart of Proposition 10.2. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

abbrev FlagUpperEntry (k : ℕ) := Σ j : Fin k, {i : Fin k // i ≤ j}
abbrev SchurFlagChartIndex (k m : ℕ) :=
  (FlagLowerEntry k ⊕ (Fin k × Fin m)) ⊕ FlagUpperEntry k
abbrev SchurFlagChartCoordinates (k m : ℕ) := SchurFlagChartIndex k m → ℂ

variable {k m : ℕ}

/-- A matrix coordinate inserted at its designated entry. -/
def flagMatrixInsert {ι ι' J : Type*} [Fintype J] [DecidableEq ι] [DecidableEq ι']
    (row : J → ι) (col : J → ι') : (J → ℂ) →ₗ[ℂ] Matrix ι ι' ℂ where
  toFun x := ∑ j, x j • Matrix.single (row j) (col j) 1
  map_add' x y := by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem flagMatrixInsert_single {ι ι' J : Type*}
    [Fintype J] [DecidableEq J] [DecidableEq ι] [DecidableEq ι']
    (row : J → ι) (col : J → ι') (j : J) :
    flagMatrixInsert row col (Pi.single j 1) = Matrix.single (row j) (col j) 1 := by
  change (∑ s, (Pi.single j (1:ℂ) : J → ℂ) s • Matrix.single (row s) (col s) 1) = _
  rw [Finset.sum_eq_single j,Pi.single_eq_same,one_smul]
  · intro s _ hs
    rw [Pi.single_eq_of_ne hs,zero_smul]
  · simp

def schurFlagLowerDirection (k m : ℕ) : SchurFlagChartCoordinates k m →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
  (flagMatrixInsert (fun p : FlagLowerEntry k ↦ p.2.val) Sigma.fst).comp
    (LinearMap.funLeft ℂ ℂ (Sum.inl ∘ Sum.inl))

def schurFlagComplementDirection (k m : ℕ) :
    SchurFlagChartCoordinates k m →ₗ[ℂ] Matrix (Fin m) (Fin k) ℂ :=
  (flagMatrixInsert (fun p : Fin k × Fin m ↦ p.2) Prod.fst).comp
    (LinearMap.funLeft ℂ ℂ (Sum.inl ∘ Sum.inr))

def schurFlagUpperDirection (k m : ℕ) : SchurFlagChartCoordinates k m →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
  (flagMatrixInsert (fun p : FlagUpperEntry k ↦ p.2.val) Sigma.fst).comp
    (LinearMap.funLeft ℂ ℂ Sum.inr)

theorem schurFlagLowerDirection_single_lower (p : FlagLowerEntry k) :
    schurFlagLowerDirection k m (Pi.single (.inl (.inl p)) 1) = Matrix.single p.2.val p.1 1 := by
  change flagMatrixInsert _ _ (Pi.single (.inl (.inl p)) 1 ∘ (Sum.inl ∘ Sum.inl)) = _
  rw [show Pi.single (.inl (.inl p)) (1:ℂ) ∘ (Sum.inl ∘ Sum.inl : FlagLowerEntry k → SchurFlagChartIndex k m)
    = Pi.single p 1 by ext j; by_cases hj : j = p <;> simp [hj]]
  exact flagMatrixInsert_single _ _ p

theorem schurFlagComplementDirection_single_complement (p : Fin k × Fin m) :
    schurFlagComplementDirection k m (Pi.single (.inl (.inr p)) 1) = Matrix.single p.2 p.1 1 := by
  change flagMatrixInsert _ _ (Pi.single (.inl (.inr p)) 1 ∘ (Sum.inl ∘ Sum.inr)) = _
  rw [show Pi.single (.inl (.inr p)) (1:ℂ) ∘ (Sum.inl ∘ Sum.inr : Fin k × Fin m → SchurFlagChartIndex k m)
    = Pi.single p 1 by ext j; by_cases hj : j = p <;> simp [hj]]
  exact flagMatrixInsert_single _ _ p

theorem schurFlagUpperDirection_single_upper (p : FlagUpperEntry k) :
    schurFlagUpperDirection k m (Pi.single (.inr p) 1) = Matrix.single p.2.val p.1 1 := by
  change flagMatrixInsert _ _ (Pi.single (.inr p) 1 ∘ Sum.inr) = _
  rw [show Pi.single (.inr p) (1:ℂ) ∘ (Sum.inr : FlagUpperEntry k → SchurFlagChartIndex k m)
    = Pi.single p 1 by ext j; by_cases hj : j = p <;> simp [hj]]
  exact flagMatrixInsert_single _ _ p

@[simp] theorem schurFlagLowerDirection_single_complement (p : Fin k × Fin m) :
    schurFlagLowerDirection k m (Pi.single (.inl (.inr p)) 1) = 0 := by
  change flagMatrixInsert _ _ (Pi.single (.inl (.inr p)) 1 ∘ (Sum.inl ∘ Sum.inl)) = _
  rw [show Pi.single (.inl (.inr p)) (1:ℂ) ∘
      (Sum.inl ∘ Sum.inl : FlagLowerEntry k → SchurFlagChartIndex k m) = 0 by
    ext j; simp]
  exact map_zero _

@[simp] theorem schurFlagLowerDirection_single_upper (p : FlagUpperEntry k) :
    schurFlagLowerDirection k m (Pi.single (.inr p) 1) = 0 := by
  change flagMatrixInsert _ _ (Pi.single (.inr p) 1 ∘ (Sum.inl ∘ Sum.inl)) = _
  rw [show Pi.single (.inr p) (1:ℂ) ∘
      (Sum.inl ∘ Sum.inl : FlagLowerEntry k → SchurFlagChartIndex k m) = 0 by
    ext j; simp]
  exact map_zero _

@[simp] theorem schurFlagComplementDirection_single_lower (p : FlagLowerEntry k) :
    schurFlagComplementDirection k m (Pi.single (.inl (.inl p)) 1) = 0 := by
  change flagMatrixInsert _ _ (Pi.single (.inl (.inl p)) 1 ∘ (Sum.inl ∘ Sum.inr)) = _
  rw [show Pi.single (.inl (.inl p)) (1:ℂ) ∘
      (Sum.inl ∘ Sum.inr : Fin k × Fin m → SchurFlagChartIndex k m) = 0 by
    ext j; simp]
  exact map_zero _

@[simp] theorem schurFlagComplementDirection_single_upper (p : FlagUpperEntry k) :
    schurFlagComplementDirection k m (Pi.single (.inr p) 1) = 0 := by
  change flagMatrixInsert _ _ (Pi.single (.inr p) 1 ∘ (Sum.inl ∘ Sum.inr)) = _
  rw [show Pi.single (.inr p) (1:ℂ) ∘
      (Sum.inl ∘ Sum.inr : Fin k × Fin m → SchurFlagChartIndex k m) = 0 by
    ext j; simp]
  exact map_zero _

@[simp] theorem schurFlagUpperDirection_single_lower (p : FlagLowerEntry k) :
    schurFlagUpperDirection k m (Pi.single (.inl (.inl p)) 1) = 0 := by
  change flagMatrixInsert _ _ (Pi.single (Sum.inl (Sum.inl p) : SchurFlagChartIndex k m) 1 ∘ Sum.inr) = _
  rw [show Pi.single (Sum.inl (Sum.inl p) : SchurFlagChartIndex k m) (1:ℂ) ∘
      (Sum.inr : FlagUpperEntry k → SchurFlagChartIndex k m) = 0 by
    ext j; simp]
  exact map_zero _

@[simp] theorem schurFlagUpperDirection_single_complement (p : Fin k × Fin m) :
    schurFlagUpperDirection k m (Pi.single (.inl (.inr p)) 1) = 0 := by
  change flagMatrixInsert _ _ (Pi.single (Sum.inl (Sum.inr p) : SchurFlagChartIndex k m) 1 ∘ Sum.inr) = _
  rw [show Pi.single (Sum.inl (Sum.inr p) : SchurFlagChartIndex k m) (1:ℂ) ∘
      (Sum.inr : FlagUpperEntry k → SchurFlagChartIndex k m) = 0 by
    ext j; simp]
  exact map_zero _

/-- Read the lower, complementary and upper coordinates of a residual
written in the orthonormal coordinates of the base flag. -/
def schurFlagResidualReadout (k m : ℕ) :
    (Matrix (Fin k) (Fin k) ℂ × Matrix (Fin m) (Fin k) ℂ) →ₗ[ℂ] SchurFlagChartCoordinates k m where
  toFun p := Sum.elim (Sum.elim (fun a ↦ p.1 a.2.val a.1) (fun a ↦ p.2 a.2 a.1))
    (fun a ↦ p.1 a.2.val a.1)
  map_add' p q := by
    ext ((i | i) | i) <;> rfl
  map_smul' c p := by
    ext ((i | i) | i) <;> rfl

end NHBandPoisson
