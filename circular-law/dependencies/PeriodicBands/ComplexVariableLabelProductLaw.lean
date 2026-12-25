module

public import PeriodicBands.VariableLabelProductLaw

public import PeriodicBands.ComplexVariableBlockSampling
public import PeriodicBands.OriginalRowArrayLaw
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Every original block sample is one product of independent scalar labels

The label index contains all outside coordinates and every fresh square.
Unused outside coordinates remain in the source product and can later be
integrated out by an injective coordinate restriction.
-/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def complexVariableSourceEntryLaw {F ι : Type*} (laws : F → CenteredUnitLaw) (outside : ι → ι → CenteredUnitLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) :
    (r : ℕ) → VariableLabelIndex ι v r → CenteredUnitLaw
  | 0, p => outside p.1 p.2
  | r + 1, Sum.inl p => complexVariableSourceEntryLaw laws outside v tags r p
  | r + 1, Sum.inr p => laws (tags r p.1 p.2)

def complexFlattenVariableLabels {ι : Type*} (v : ℕ → ℕ) : (r : ℕ) →
    ComplexVariableBlockSamples (ι → ι → ℂ) v r → VariableLabelIndex ι v r → ℂ
  | 0, x => Function.uncurry x
  | r + 1, x => Sum.elim (complexFlattenVariableLabels v r x.1) (Function.uncurry x.2)

theorem complexVariableSourceEntryLaw_outside {F ι : Type*} (laws : F → CenteredUnitLaw)
    (outside : ι → ι → CenteredUnitLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ) (p : ι × ι) :
    complexVariableSourceEntryLaw laws outside v tags r (variableOutsideLabelEmbedding v r p) = outside p.1 p.2 := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

theorem complexFlattenVariableLabels_outside {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (z : ComplexVariableBlockSamples (ι → ι → ℂ) v r) (p : ι × ι) :
    complexFlattenVariableLabels v r z (variableOutsideLabelEmbedding v r p) = complexVariableOutside v r z p.1 p.2 := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih z.1

theorem complexFlattenVariableLabels_measurePreserving {F ι : Type*} [Fintype ι]
    (laws : F → CenteredUnitLaw) (outside : ι → ι → CenteredUnitLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ) :
    MeasurePreserving (complexFlattenVariableLabels (ι := ι) v r)
      (complexVariableBlockLaw
        (Measure.pi (fun i => Measure.pi (fun j => (outside i j).law))) laws v tags r)
      (Measure.pi (fun p => (complexVariableSourceEntryLaw laws outside v tags r p).law)) := by
  induction r with
  | zero => exact independent_rows_uncurry_measurePreserving (fun p : ι × ι => (outside p.1 p.2).law)
  | succ r ih =>
      have hFresh := independent_rows_uncurry_measurePreserving
        (fun p : Fin (v r) × Fin (v r) => (laws (tags r p.1 p.2)).law)
      have hJoin := measurePreserving_sumPiEquivProdPi_symm
        (fun p : VariableLabelIndex ι v r ⊕ (Fin (v r) × Fin (v r)) =>
          (complexVariableSourceEntryLaw laws outside v tags (r + 1) p).law)
      have hEq : complexFlattenVariableLabels (ι := ι) v (r + 1) =
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : VariableLabelIndex ι v r ⊕ (Fin (v r) × Fin (v r)) => ℂ)).symm ∘
            Prod.map (complexFlattenVariableLabels (ι := ι) v r) Function.uncurry := by
        funext z p
        cases p <;> rfl
      rw [hEq]
      exact hJoin.comp (ih.prod hFresh)

end PeriodicBands
