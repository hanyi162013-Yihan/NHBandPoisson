module

public import NHBandPoisson.SchurFlagDensityCoarea
public import NHBandPoisson.SchurFlagSplitDensity
public import NHBandPoisson.SchurFlagInvariantRoots

/-! In the split matrix coordinates the regular fibres are precisely
the invariant ordered flags of the assembled matrix. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m
variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k := k) S)

theorem schurFlagSplitFiber_iff
    (y : E × SchurFlagFreeRows S q) (x : E)
    (hS : (schurFlagSplitMatrix S q y).charpoly.Separable)
    (hMinor : schurFlagSplitMatrix S q y * schurFlagLocalFrame x =
      schurFlagLocalFrame x * schurFlagUpperDirection k m x →
        ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
          (schurFlagLocalFrame x) r).det ≠ 0) :
    let a := schurFlagSupportedPivotEmbedding S q
    let B := schurFlagFreeMatrix S q
    ((x,y.2) ∈ schurFlagRegularParameterSet a 1 B 0 ∧
      schurFlagAnchoredPivot a 1 (B y.2) 0 x = y.1) ↔
      schurFlagSplitMatrix S q y * schurFlagLocalFrame x =
        schurFlagLocalFrame x * schurFlagUpperDirection k m x := by
  intro a B
  let p := schurFlagAnchoredPivot a 1 (B y.2) 0 x
  let C := schurFlagPivotCoordinates k m
  have he (h : p = y.1) :
      schurFlagPivotCompletedMatrix a 1 (B y.2) 0 x = schurFlagSplitMatrix S q y := by
    change B y.2 + schurFlagInsertPivots a (C.symm p) =
      B y.2 + schurFlagInsertPivots a (C.symm y.1)
    rw [h]
  constructor
  · rintro ⟨hm,hp⟩
    have hi := schurFlagPivotCompletedMatrix_invariant a 1 (B y.2) 0 x hm.1
    rw [he hp,Matrix.one_mul,zero_add] at hi
    exact hi
  · intro hI
    have hm (r : R) : (schurFlagRowPivotBlock a ((1 : Matrix R R ℂ) * schurFlagLocalFrame x) r).det ≠ 0 := by
      rw [Matrix.one_mul]
      exact hMinor hI r
    have hh : (B y.2 + schurFlagInsertPivots a (C.symm y.1)) * ((1 : Matrix R R ℂ) * schurFlagLocalFrame x) =
        ((1 : Matrix R R ℂ) * schurFlagLocalFrame x) * (0 + schurFlagUpperDirection k m x) := by
      rw [Matrix.one_mul,zero_add]
      exact hI
    have hU := schurFlagSolvePivots_unique a ((1 : Matrix R R ℂ) * schurFlagLocalFrame x)
      (0 + schurFlagUpperDirection k m x) (B y.2) (C.symm y.1) hm hh
    have hp : p = y.1 := by
      change C (schurFlagSolvePivots a ((1 : Matrix R R ℂ) * schurFlagLocalFrame x)
        (0 + schurFlagUpperDirection k m x) (B y.2)) = y.1
      rw [← hU, LinearEquiv.apply_symm_apply]
    refine ⟨⟨hm,?_⟩,hp⟩
    rwa [he hp]

theorem tsum_schurFlagSplitFiber_eq
    (y : E × SchurFlagFreeRows S q)
    (hS : (schurFlagSplitMatrix S q y).charpoly.Separable)
    (hMinor : ∀ x : SchurFlagInvariantPoints (schurFlagSplitMatrix S q y),
      ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
        (schurFlagLocalFrame x.val) r).det ≠ 0)
    (g : E → ℝ≥0∞) :
    let a := schurFlagSupportedPivotEmbedding S q
    let B := schurFlagFreeMatrix S q
    (∑' x : {x : E | (x,y.2) ∈ schurFlagRegularParameterSet a 1 B 0 ∧
        schurFlagAnchoredPivot a 1 (B y.2) 0 x = y.1}, g x) =
      ∑' x : SchurFlagInvariantPoints (schurFlagSplitMatrix S q y), g x := by
  intro a B
  let e : {x : E | (x,y.2) ∈ schurFlagRegularParameterSet a 1 B 0 ∧
      schurFlagAnchoredPivot a 1 (B y.2) 0 x = y.1} ≃
      SchurFlagInvariantPoints (schurFlagSplitMatrix S q y) :=
    Equiv.subtypeEquivRight (fun x ↦ schurFlagSplitFiber_iff S q y x hS
      (fun h ↦ hMinor ⟨x,h⟩))
  exact e.tsum_eq (fun x ↦ g x)

end NHBandPoisson
