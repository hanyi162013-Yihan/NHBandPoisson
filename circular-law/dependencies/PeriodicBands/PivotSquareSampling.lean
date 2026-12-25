module

public import PeriodicBands.OriginalArrayCoordinateOrder
public import Mathlib.Probability.ProductMeasure

/-! # Expose every label touching the pivot and retain the exact independent bottom square -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

abbrev PivotSquareOutside (Ω : Type*) (r s : ℕ) :=
  (Fin r → (Fin r ⊕ Fin s) → Ω) × (Fin s → Fin r → Ω)

def splitPivotSquare {Ω : Type*} {r s : ℕ}
    (x : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → Ω) :
    PivotSquareOutside Ω r s × (Fin s → Fin s → Ω) :=
  ((fun i j => x (Sum.inl i) j, fun i j => x (Sum.inr i) (Sum.inl j)),
    fun i j => x (Sum.inr i) (Sum.inr j))

def assemblePivotSquare {Ω : Type*} {r s : ℕ} (outside : PivotSquareOutside Ω r s)
    (fresh : Fin s → Fin s → Ω) : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → Ω
  | Sum.inl i, j => outside.1 i j
  | Sum.inr i, Sum.inl j => outside.2 i j
  | Sum.inr i, Sum.inr j => fresh i j

theorem assemble_pivot_square_split {Ω : Type*} {r s : ℕ}
    (x : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → Ω) :
    assemblePivotSquare (splitPivotSquare x).1 (splitPivotSquare x).2 = x := by
  funext i j
  cases i <;> cases j <;> rfl

theorem split_pivot_square_assemble {Ω : Type*} {r s : ℕ}
    (outside : PivotSquareOutside Ω r s) (fresh : Fin s → Fin s → Ω) :
    splitPivotSquare (assemblePivotSquare outside fresh) = (outside, fresh) := by
  apply Prod.ext
  · apply Prod.ext
    · funext i j
      rfl
    · funext i j
      rfl
  · funext i j
    rfl

theorem split_pivot_square_measurePreserving {Ω : Type*} [MeasurableSpace Ω] {r s : ℕ}
    (μ : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → Measure Ω)
    [∀ i j, IsProbabilityMeasure (μ i j)] :
    MeasurePreserving (splitPivotSquare (Ω := Ω) (r := r) (s := s))
      (Measure.pi (fun i => Measure.pi (μ i)))
      (((Measure.pi (fun i : Fin r => Measure.pi (fun j => μ (Sum.inl i) j))).prod
          (Measure.pi (fun i : Fin s => Measure.pi (fun j : Fin r => μ (Sum.inr i) (Sum.inl j))))).prod
        (Measure.pi (fun i : Fin s => Measure.pi (fun j : Fin s => μ (Sum.inr i) (Sum.inr j))))) := by
  let μP := Measure.pi (fun i : Fin r => Measure.pi (fun j => μ (Sum.inl i) j))
  let μL := fun i : Fin s => Measure.pi (fun j : Fin r => μ (Sum.inr i) (Sum.inl j))
  let μF := fun i : Fin s => Measure.pi (fun j : Fin s => μ (Sum.inr i) (Sum.inr j))
  have hRows := measurePreserving_sumPiEquivProdPi (fun i : Fin r ⊕ Fin s => Measure.pi (μ i))
  have hPi := measurePreserving_pi (fun i : Fin s => Measure.pi (μ (Sum.inr i)))
    (fun i => (μL i).prod (μF i))
    (fun i => measurePreserving_sumPiEquivProdPi (μ (Sum.inr i)))
  have hArrow := measurePreserving_arrowProdEquivProdArrow (Fin r → Ω) (Fin s → Ω) (Fin s) μL μF
  have hAssoc := (measurePreserving_prodAssoc μP (Measure.pi μL) (Measure.pi μF)).symm
  exact hAssoc.comp (((MeasurePreserving.id μP).prod (hArrow.comp hPi)).comp hRows)

theorem assemble_pivot_square_measurable {Ω : Type*} [MeasurableSpace Ω] (r s : ℕ) :
    Measurable (fun p : PivotSquareOutside Ω r s × (Fin s → Fin s → Ω) =>
      assemblePivotSquare p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  cases i with
  | inl i =>
      change Measurable (fun p : PivotSquareOutside Ω r s × (Fin s → Fin s → Ω) => p.1.1 i j)
      fun_prop
  | inr i =>
      cases j with
      | inl j =>
          change Measurable (fun p : PivotSquareOutside Ω r s × (Fin s → Fin s → Ω) => p.1.2 i j)
          fun_prop
      | inr j =>
          change Measurable (fun p : PivotSquareOutside Ω r s × (Fin s → Fin s → Ω) => p.2 i j)
          fun_prop

theorem ordered_pivot_square_measurePreserving {Ω : Type*} [MeasurableSpace Ω] {N r s : ℕ}
    (μ : Fin N → Fin N → Measure Ω) [∀ i j, IsProbabilityMeasure (μ i j)]
    (rows cols : (Fin r ⊕ Fin s) ≃ Fin N) :
    MeasurePreserving (fun x : Fin N → Fin N → Ω => splitPivotSquare (fun i j => x (rows i) (cols j)))
      (Measure.pi (fun i => Measure.pi (μ i)))
      (((Measure.pi (fun i : Fin r => Measure.pi (fun j => μ (rows (Sum.inl i)) (cols j)))).prod
          (Measure.pi (fun i : Fin s => Measure.pi (fun j : Fin r => μ (rows (Sum.inr i)) (cols (Sum.inl j)))))).prod
        (Measure.pi (fun i : Fin s => Measure.pi (fun j : Fin s => μ (rows (Sum.inr i)) (cols (Sum.inr j)))))) := by
  exact (split_pivot_square_measurePreserving (fun i j => μ (rows i) (cols j))).comp
    (original_array_reindex_measurePreserving μ rows cols)

end PeriodicBands
