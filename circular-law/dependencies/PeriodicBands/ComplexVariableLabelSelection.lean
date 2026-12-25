module

public import PeriodicBands.VariableLabelSelection

public import PeriodicBands.ComplexVariableLabelProductLaw
public import PeriodicBands.OriginalCoordinateSelection

/-! # Exact independent scalar-label selection for the flat original matrix

Every matrix entry selects one original source label. A physical-coordinate
left inverse proves that the selection is injective, so all selected entry
labels retain their original independent product law.
-/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def complexVariableFlatLabels {ι : Type*} (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ↪ ι)
    (z : ComplexVariableBlockSamples (ι → ι → ℂ) v r) : VariableBlockIndex v r → VariableBlockIndex v r → ℂ :=
  fun i j => complexFlattenVariableLabels v r z (variableEntryLabelSelection v r e i j)

def complexVariableFlatEntryLaw {F ι : Type*} (laws : F → CenteredUnitLaw) (outside : ι → ι → CenteredUnitLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v r ↪ ι) (i j : VariableBlockIndex v r) : CenteredUnitLaw :=
  complexVariableSourceEntryLaw laws outside v tags r (variableEntryLabelSelection v r e i j)

theorem complexVariableFlatLabels_succ_inl_inl {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v (r + 1) ↪ ι) (z : ComplexVariableBlockSamples (ι → ι → ℂ) v (r + 1))
    (i j : VariableBlockIndex v r) :
    complexVariableFlatLabels v (r + 1) e z (Sum.inl i) (Sum.inl j) =
      complexVariableFlatLabels v r (Function.Embedding.inl.trans e) z.1 i j := rfl

theorem complexVariableFlatLabels_succ_inl_inr {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v (r + 1) ↪ ι) (z : ComplexVariableBlockSamples (ι → ι → ℂ) v (r + 1))
    (i : VariableBlockIndex v r) (j : Fin (v r)) :
    complexVariableFlatLabels v (r + 1) e z (Sum.inl i) (Sum.inr j) =
      complexVariableOutside v r z.1 (e (Sum.inl i)) (e (Sum.inr j)) :=
  complexFlattenVariableLabels_outside v r z.1 _

theorem complexVariableFlatLabels_succ_inr_inl {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v (r + 1) ↪ ι) (z : ComplexVariableBlockSamples (ι → ι → ℂ) v (r + 1))
    (i : Fin (v r)) (j : VariableBlockIndex v r) :
    complexVariableFlatLabels v (r + 1) e z (Sum.inr i) (Sum.inl j) =
      complexVariableOutside v r z.1 (e (Sum.inr i)) (e (Sum.inl j)) :=
  complexFlattenVariableLabels_outside v r z.1 _

theorem complexVariableFlatLabels_succ_inr_inr {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v (r + 1) ↪ ι) (z : ComplexVariableBlockSamples (ι → ι → ℂ) v (r + 1))
    (i j : Fin (v r)) : complexVariableFlatLabels v (r + 1) e z (Sum.inr i) (Sum.inr j) = z.2 i j := rfl

theorem complexVariableFlatEntryLaw_succ_inr_inr {F ι : Type*} (laws : F → CenteredUnitLaw)
    (outside : ι → ι → CenteredUnitLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v (r + 1) ↪ ι) (i j : Fin (v r)) :
    complexVariableFlatEntryLaw laws outside v tags (r + 1) e (Sum.inr i) (Sum.inr j) = laws (tags r i j) := rfl

theorem complexVariableFlatEntryLaw_succ_inl_inr {F ι : Type*} (laws : F → CenteredUnitLaw)
    (outside : ι → ι → CenteredUnitLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v (r + 1) ↪ ι) (i : VariableBlockIndex v r) (j : Fin (v r)) :
    complexVariableFlatEntryLaw laws outside v tags (r + 1) e (Sum.inl i) (Sum.inr j) =
      outside (e (Sum.inl i)) (e (Sum.inr j)) := complexVariableSourceEntryLaw_outside laws outside v tags r _

theorem complexVariableFlatLabels_measurePreserving {F ι : Type*} [Fintype ι]
    (laws : F → CenteredUnitLaw) (outside : ι → ι → CenteredUnitLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v r ↪ ι) :
    MeasurePreserving (complexVariableFlatLabels v r e)
      (complexVariableBlockLaw (Measure.pi (fun i => Measure.pi (fun j => (outside i j).law))) laws v tags r)
      (Measure.pi (fun i => Measure.pi (fun j => (complexVariableFlatEntryLaw laws outside v tags r e i j).law))) := by
  let f := variableEntryLabelSelectionEmbedding v r e
  have hFlat := complexFlattenVariableLabels_measurePreserving laws outside v tags r
  have hSelect := independent_coordinate_restriction_measurePreserving
    (fun p => (complexVariableSourceEntryLaw laws outside v tags r p).law) f f.injective
  have hUnc : MeasurePreserving
      (MeasurableEquiv.curry (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ).symm
      (Measure.pi (fun i => Measure.pi (fun j => (complexVariableFlatEntryLaw laws outside v tags r e i j).law)))
      (Measure.pi (fun p : VariableBlockIndex v r × VariableBlockIndex v r =>
        (complexVariableFlatEntryLaw laws outside v tags r e p.1 p.2).law)) :=
    by
      simpa only [MeasurableEquiv.coe_curry_symm] using independent_rows_uncurry_measurePreserving
        (fun p : VariableBlockIndex v r × VariableBlockIndex v r =>
          (complexVariableFlatEntryLaw laws outside v tags r e p.1 p.2).law)
  exact hUnc.symm.comp (hSelect.comp hFlat)

end PeriodicBands
