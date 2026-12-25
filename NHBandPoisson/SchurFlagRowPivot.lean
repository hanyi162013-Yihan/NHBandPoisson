module

public import NHBandPoisson.PinnedIntervalCandidateIdentity
public import NHBandPoisson.SchurFlagChartDirections

/-! Square row systems for the pivot entries of the Schur flag constraint. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix

namespace NHBandPoisson

variable {R : Type*} {k : ℕ}

abbrev SchurFlagRows (R : Type*) (k : ℕ) := R → Fin k → ℂ

def schurFlagRowPivotBlock (q : R → Fin k ↪ R) (V : Matrix R (Fin k) ℂ) (r : R) :
    Matrix (Fin k) (Fin k) ℂ :=
  .of fun j i ↦ V (q r i) j

/-- Each pivot row contributes to the constraint only in its own row. -/
def schurFlagRowPivotAction (q : R → Fin k ↪ R) (V : Matrix R (Fin k) ℂ) :
    SchurFlagRows R k →ₗ[ℂ] SchurFlagRows R k :=
  LinearMap.pi (fun r ↦ (schurFlagRowPivotBlock q V r).toLin'.comp (LinearMap.proj r))

theorem schurFlagRowPivotAction_apply (q : R → Fin k ↪ R) (V : Matrix R (Fin k) ℂ)
    (p : SchurFlagRows R k) (r : R) :
    schurFlagRowPivotAction q V p r = schurFlagRowPivotBlock q V r *ᵥ p r := rfl

theorem det_schurFlagRowPivotAction [Fintype R] (q : R → Fin k ↪ R) (V : Matrix R (Fin k) ℂ) :
    LinearMap.det (schurFlagRowPivotAction q V) = ∏ r, (schurFlagRowPivotBlock q V r).det := by
  unfold schurFlagRowPivotAction
  rw [LinearMap.det_pi]
  simp only [LinearMap.det_toLin']

theorem abs_det_schurFlagRowPivotAction [Fintype R] (q : R → Fin k ↪ R) (V : Matrix R (Fin k) ℂ) :
    |LinearMap.det ((schurFlagRowPivotAction q V).restrictScalars ℝ)| =
      ∏ r, ‖(schurFlagRowPivotBlock q V r).det‖ ^ 2 := by
  rw [LinearMap.det_restrictScalars,det_schurFlagRowPivotAction,Algebra.norm_complex_eq]
  change |Complex.normSq (∏ r, (schurFlagRowPivotBlock q V r).det)| = _
  rw [abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,norm_prod,Finset.prod_pow]

/-- Matrix with the specified pivot entries and zero free entries. -/
def schurFlagInsertPivots (q : R → Fin k ↪ R) (p : SchurFlagRows R k) : Matrix R R ℂ := by
  classical
  exact .of fun r j ↦ if h : j ∈ range (q r) then p r (h.choose) else 0

@[simp] theorem schurFlagInsertPivots_apply_pivot (q : R → Fin k ↪ R)
    (p : SchurFlagRows R k) (r : R) (i : Fin k) :
    schurFlagInsertPivots q p r (q r i) = p r i := by
  classical
  let h : q r i ∈ range (q r) := mem_range_self i
  have he : h.choose = i := (q r).injective h.choose_spec
  change (if h' : q r i ∈ range (q r) then p r h'.choose else 0) = _
  rw [dite_eq_left h,he]

@[simp] theorem schurFlagInsertPivots_apply_free (q : R → Fin k ↪ R)
    (p : SchurFlagRows R k) (r : R) (j : R) (h : j ∉ range (q r)) :
    schurFlagInsertPivots q p r j = 0 := by
  classical
  change (if h' : j ∈ range (q r) then p r h'.choose else 0) = _
  exact dite_eq_right h

@[simp] theorem schurFlagInsertPivots_zero (q : R → Fin k ↪ R) :
    schurFlagInsertPivots q 0 = 0 := by
  ext r j
  by_cases hj : j ∈ range (q r)
  · obtain ⟨i,rfl⟩ := hj
    rw [schurFlagInsertPivots_apply_pivot]
    rfl
  · rw [schurFlagInsertPivots_apply_free _ _ _ _ hj]
    rfl

variable [Fintype R]

theorem schurFlagInsertPivots_mul (q : R → Fin k ↪ R) (V : Matrix R (Fin k) ℂ)
    (p : SchurFlagRows R k) :
    schurFlagInsertPivots q p * V = Matrix.of (schurFlagRowPivotAction q V p) := by
  ext r j
  rw [Matrix.of_apply, schurFlagRowPivotAction_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [sum_eq_sum_embedding_of_zero_outside (q r) _ (fun l hl ↦ by simp [hl])]
  simp only [schurFlagInsertPivots_apply_pivot, schurFlagRowPivotBlock, Matrix.of_apply, mul_comm]

/-- Pivot entries of the unique rowwise completion of the free matrix. -/
def schurFlagSolvePivots (q : R → Fin k ↪ R) (V : Matrix R (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (F : Matrix R R ℂ) : SchurFlagRows R k :=
  fun r ↦ (schurFlagRowPivotBlock q V r)⁻¹ *ᵥ (V * A - F * V) r

theorem schurFlagSolvePivots_satisfies (q : R → Fin k ↪ R) (V : Matrix R (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (F : Matrix R R ℂ)
    (hV : ∀ r, (schurFlagRowPivotBlock q V r).det ≠ 0) :
    (F + schurFlagInsertPivots q (schurFlagSolvePivots q V A F)) * V = V * A := by
  rw [Matrix.add_mul, schurFlagInsertPivots_mul, ← eq_sub_iff_add_eq']
  ext r j
  rw [Matrix.of_apply, schurFlagRowPivotAction_apply, schurFlagSolvePivots, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hV r)), Matrix.one_mulVec]

theorem schurFlagSolvePivots_unique (q : R → Fin k ↪ R) (V : Matrix R (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (F : Matrix R R ℂ) (p : SchurFlagRows R k)
    (hV : ∀ r, (schurFlagRowPivotBlock q V r).det ≠ 0)
    (hp : (F + schurFlagInsertPivots q p) * V = V * A) :
    p = schurFlagSolvePivots q V A F := by
  rw [Matrix.add_mul, schurFlagInsertPivots_mul, add_comm, ← eq_sub_iff_add_eq] at hp
  funext r
  have hr := congrArg (fun M : Matrix R (Fin k) ℂ ↦ M r) hp
  change schurFlagRowPivotAction q V p r = _ at hr
  rw [schurFlagRowPivotAction_apply] at hr
  rw [schurFlagSolvePivots, ← hr, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hV r)), Matrix.one_mulVec]

end NHBandPoisson
