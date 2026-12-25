module

public import PeriodicBands.VariableBlockSampling
public import PeriodicBands.OriginalRowArrayLaw
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Every original block sample is one product of independent scalar labels

The label index contains all outside coordinates and every fresh square.
Unused outside coordinates remain in the source product and can later be
integrated out by an injective coordinate restriction.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def VariableLabelIndex (ι : Type*) (v : ℕ → ℕ) : ℕ → Type _
  | 0 => ι × ι
  | r + 1 => VariableLabelIndex ι v r ⊕ (Fin (v r) × Fin (v r))

instance variableLabelIndexFintype (ι : Type*) [Fintype ι] (v : ℕ → ℕ) (r : ℕ) :
    Fintype (VariableLabelIndex ι v r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype (ι × ι))
  | succ r ih =>
      letI := ih
      exact inferInstanceAs (Fintype (VariableLabelIndex ι v r ⊕ (Fin (v r) × Fin (v r))))

def variableSourceEntryLaw {F ι : Type*} (laws : F → RealEntryLaw) (outside : ι → ι → RealEntryLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) :
    (r : ℕ) → VariableLabelIndex ι v r → RealEntryLaw
  | 0, p => outside p.1 p.2
  | r + 1, Sum.inl p => variableSourceEntryLaw laws outside v tags r p
  | r + 1, Sum.inr p => laws (tags r p.1 p.2)

def flattenVariableLabels {ι : Type*} (v : ℕ → ℕ) : (r : ℕ) →
    VariableBlockSamples (ι → ι → ℝ) v r → VariableLabelIndex ι v r → ℝ
  | 0, x => Function.uncurry x
  | r + 1, x => Sum.elim (flattenVariableLabels v r x.1) (Function.uncurry x.2)

def variableOutsideLabelEmbedding {ι : Type*} (v : ℕ → ℕ) :
    (r : ℕ) → (ι × ι) ↪ VariableLabelIndex ι v r
  | 0 => Function.Embedding.refl _
  | r + 1 => (variableOutsideLabelEmbedding v r).trans Function.Embedding.inl

theorem variableSourceEntryLaw_outside {F ι : Type*} (laws : F → RealEntryLaw)
    (outside : ι → ι → RealEntryLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ) (p : ι × ι) :
    variableSourceEntryLaw laws outside v tags r (variableOutsideLabelEmbedding v r p) = outside p.1 p.2 := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

theorem flattenVariableLabels_outside {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (z : VariableBlockSamples (ι → ι → ℝ) v r) (p : ι × ι) :
    flattenVariableLabels v r z (variableOutsideLabelEmbedding v r p) = variableOutside v r z p.1 p.2 := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih z.1

theorem flattenVariableLabels_measurePreserving {F ι : Type*} [Fintype ι]
    (laws : F → RealEntryLaw) (outside : ι → ι → RealEntryLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ) :
    MeasurePreserving (flattenVariableLabels (ι := ι) v r)
      (originalVariableBlockLaw
        (Measure.pi (fun i => Measure.pi (fun j => (outside i j).law))) laws v tags r)
      (Measure.pi (fun p => (variableSourceEntryLaw laws outside v tags r p).law)) := by
  induction r with
  | zero => exact independent_rows_uncurry_measurePreserving (fun p : ι × ι => (outside p.1 p.2).law)
  | succ r ih =>
      have hFresh := independent_rows_uncurry_measurePreserving
        (fun p : Fin (v r) × Fin (v r) => (laws (tags r p.1 p.2)).law)
      have hJoin := measurePreserving_sumPiEquivProdPi_symm
        (fun p : VariableLabelIndex ι v r ⊕ (Fin (v r) × Fin (v r)) =>
          (variableSourceEntryLaw laws outside v tags (r + 1) p).law)
      have hEq : flattenVariableLabels (ι := ι) v (r + 1) =
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : VariableLabelIndex ι v r ⊕ (Fin (v r) × Fin (v r)) => ℝ)).symm ∘
            Prod.map (flattenVariableLabels (ι := ι) v r) Function.uncurry := by
        funext z p
        cases p <;> rfl
      rw [hEq]
      exact hJoin.comp (ih.prod hFresh)

end PeriodicBands
