module

public import PeriodicBands.VariableLabelProductLaw
public import PeriodicBands.OriginalCoordinateSelection

/-! # Exact independent scalar-label selection for the flat original matrix

Every matrix entry selects one original source label. A physical-coordinate
left inverse proves that the selection is injective, so all selected entry
labels retain their original independent product law.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def variableLabelPhysicalCoordinates {ι : Type*} (v : ℕ → ℕ) : (r : ℕ) →
    (VariableBlockIndex v r ↪ ι) → VariableLabelIndex ι v r → ι × ι
  | 0, _, p => p
  | r + 1, e, Sum.inl p => variableLabelPhysicalCoordinates v r (Function.Embedding.inl.trans e) p
  | r + 1, e, Sum.inr p => (e (Sum.inr p.1), e (Sum.inr p.2))

theorem variableLabelPhysicalCoordinates_outside {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ↪ ι) (p : ι × ι) :
    variableLabelPhysicalCoordinates v r e (variableOutsideLabelEmbedding v r p) = p := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih (Function.Embedding.inl.trans e)

def variableEntryLabelSelection {ι : Type*} (v : ℕ → ℕ) : (r : ℕ) →
    (VariableBlockIndex v r ↪ ι) → VariableBlockIndex v r → VariableBlockIndex v r → VariableLabelIndex ι v r
  | 0, _, i, _ => Fin.elim0 i
  | r + 1, e, Sum.inl i, Sum.inl j =>
      Sum.inl (variableEntryLabelSelection v r (Function.Embedding.inl.trans e) i j)
  | r + 1, e, Sum.inl i, Sum.inr j =>
      Sum.inl (variableOutsideLabelEmbedding v r (e (Sum.inl i), e (Sum.inr j)))
  | r + 1, e, Sum.inr i, Sum.inl j =>
      Sum.inl (variableOutsideLabelEmbedding v r (e (Sum.inr i), e (Sum.inl j)))
  | r + 1, _, Sum.inr i, Sum.inr j => Sum.inr (i, j)

theorem variableEntryLabelSelection_physical {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ↪ ι) (i j : VariableBlockIndex v r) :
    variableLabelPhysicalCoordinates v r e (variableEntryLabelSelection v r e i j) = (e i, e j) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
      cases i with
      | inl i =>
          cases j with
          | inl j => exact ih (Function.Embedding.inl.trans e) i j
          | inr j => exact variableLabelPhysicalCoordinates_outside v r (Function.Embedding.inl.trans e) _
      | inr i =>
          cases j with
          | inl j => exact variableLabelPhysicalCoordinates_outside v r (Function.Embedding.inl.trans e) _
          | inr j => rfl

def variableEntryLabelSelectionEmbedding {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ↪ ι) : (VariableBlockIndex v r × VariableBlockIndex v r) ↪ VariableLabelIndex ι v r where
  toFun p := variableEntryLabelSelection v r e p.1 p.2
  inj' := by
    intro p q hpq
    have h := congrArg (variableLabelPhysicalCoordinates v r e) hpq
    rw [variableEntryLabelSelection_physical, variableEntryLabelSelection_physical] at h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))

def variableFlatLabels {ι : Type*} (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ↪ ι)
    (z : VariableBlockSamples (ι → ι → ℝ) v r) : VariableBlockIndex v r → VariableBlockIndex v r → ℝ :=
  fun i j => flattenVariableLabels v r z (variableEntryLabelSelection v r e i j)

def variableFlatEntryLaw {F ι : Type*} (laws : F → RealEntryLaw) (outside : ι → ι → RealEntryLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v r ↪ ι) (i j : VariableBlockIndex v r) : RealEntryLaw :=
  variableSourceEntryLaw laws outside v tags r (variableEntryLabelSelection v r e i j)

theorem variableFlatLabels_succ_inl_inl {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v (r + 1) ↪ ι) (z : VariableBlockSamples (ι → ι → ℝ) v (r + 1))
    (i j : VariableBlockIndex v r) :
    variableFlatLabels v (r + 1) e z (Sum.inl i) (Sum.inl j) =
      variableFlatLabels v r (Function.Embedding.inl.trans e) z.1 i j := rfl

theorem variableFlatLabels_succ_inl_inr {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v (r + 1) ↪ ι) (z : VariableBlockSamples (ι → ι → ℝ) v (r + 1))
    (i : VariableBlockIndex v r) (j : Fin (v r)) :
    variableFlatLabels v (r + 1) e z (Sum.inl i) (Sum.inr j) =
      variableOutside v r z.1 (e (Sum.inl i)) (e (Sum.inr j)) :=
  flattenVariableLabels_outside v r z.1 _

theorem variableFlatLabels_succ_inr_inl {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v (r + 1) ↪ ι) (z : VariableBlockSamples (ι → ι → ℝ) v (r + 1))
    (i : Fin (v r)) (j : VariableBlockIndex v r) :
    variableFlatLabels v (r + 1) e z (Sum.inr i) (Sum.inl j) =
      variableOutside v r z.1 (e (Sum.inr i)) (e (Sum.inl j)) :=
  flattenVariableLabels_outside v r z.1 _

theorem variableFlatLabels_succ_inr_inr {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v (r + 1) ↪ ι) (z : VariableBlockSamples (ι → ι → ℝ) v (r + 1))
    (i j : Fin (v r)) : variableFlatLabels v (r + 1) e z (Sum.inr i) (Sum.inr j) = z.2 i j := rfl

theorem variableFlatEntryLaw_succ_inr_inr {F ι : Type*} (laws : F → RealEntryLaw)
    (outside : ι → ι → RealEntryLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v (r + 1) ↪ ι) (i j : Fin (v r)) :
    variableFlatEntryLaw laws outside v tags (r + 1) e (Sum.inr i) (Sum.inr j) = laws (tags r i j) := rfl

theorem variableFlatEntryLaw_succ_inl_inr {F ι : Type*} (laws : F → RealEntryLaw)
    (outside : ι → ι → RealEntryLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v (r + 1) ↪ ι) (i : VariableBlockIndex v r) (j : Fin (v r)) :
    variableFlatEntryLaw laws outside v tags (r + 1) e (Sum.inl i) (Sum.inr j) =
      outside (e (Sum.inl i)) (e (Sum.inr j)) := variableSourceEntryLaw_outside laws outside v tags r _

theorem variableFlatLabels_measurePreserving {F ι : Type*} [Fintype ι]
    (laws : F → RealEntryLaw) (outside : ι → ι → RealEntryLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v r ↪ ι) :
    MeasurePreserving (variableFlatLabels v r e)
      (originalVariableBlockLaw (Measure.pi (fun i => Measure.pi (fun j => (outside i j).law))) laws v tags r)
      (Measure.pi (fun i => Measure.pi (fun j => (variableFlatEntryLaw laws outside v tags r e i j).law))) := by
  let f := variableEntryLabelSelectionEmbedding v r e
  have hFlat := flattenVariableLabels_measurePreserving laws outside v tags r
  have hSelect := independent_coordinate_restriction_measurePreserving
    (fun p => (variableSourceEntryLaw laws outside v tags r p).law) f f.injective
  have hUnc : MeasurePreserving
      (MeasurableEquiv.curry (VariableBlockIndex v r) (VariableBlockIndex v r) ℝ).symm
      (Measure.pi (fun i => Measure.pi (fun j => (variableFlatEntryLaw laws outside v tags r e i j).law)))
      (Measure.pi (fun p : VariableBlockIndex v r × VariableBlockIndex v r =>
        (variableFlatEntryLaw laws outside v tags r e p.1 p.2).law)) :=
    by
      simpa only [MeasurableEquiv.coe_curry_symm] using independent_rows_uncurry_measurePreserving
        (fun p : VariableBlockIndex v r × VariableBlockIndex v r =>
          (variableFlatEntryLaw laws outside v tags r e p.1 p.2).law)
  exact hUnc.symm.comp (hSelect.comp hFlat)

end PeriodicBands
