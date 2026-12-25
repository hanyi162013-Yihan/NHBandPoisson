module

public import PeriodicBands.OriginalRectangularNoise
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Original sampling of diagonal blocks with different widths -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def VariableBlockIndex (v : ℕ → ℕ) : ℕ → Type
  | 0 => Fin 0
  | r + 1 => VariableBlockIndex v r ⊕ Fin (v r)

instance variableBlockIndexFintype (v : ℕ → ℕ) (r : ℕ) : Fintype (VariableBlockIndex v r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype (Fin 0))
  | succ r ih =>
      letI := ih
      exact inferInstanceAs (Fintype (VariableBlockIndex v r ⊕ Fin (v r)))

instance variableBlockIndexDecidableEq (v : ℕ → ℕ) (r : ℕ) : DecidableEq (VariableBlockIndex v r) := by
  induction r with
  | zero => exact inferInstanceAs (DecidableEq (Fin 0))
  | succ r ih =>
      letI := ih
      exact inferInstanceAs (DecidableEq (VariableBlockIndex v r ⊕ Fin (v r)))

def variableBlockDimension (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => variableBlockDimension v r + v r

theorem variableBlockIndex_card (v : ℕ → ℕ) (r : ℕ) :
    Fintype.card (VariableBlockIndex v r) = variableBlockDimension v r := by
  induction r with
  | zero => simp only [VariableBlockIndex, variableBlockDimension, Fintype.card_fin]
  | succ r ih =>
      change Fintype.card (VariableBlockIndex v r ⊕ Fin (v r)) = variableBlockDimension v r + v r
      rw [Fintype.card_sum, ih, Fintype.card_fin]

theorem variableBlockWidth_le_dimension (v : ℕ → ℕ) (r k : ℕ) (hk : k < r) :
    v k ≤ variableBlockDimension v r := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
      by_cases hkr : k < r
      · exact (ih k hkr).trans (Nat.le_add_right _ _)
      · have hEq : k = r := by omega
        subst k
        change v r ≤ variableBlockDimension v r + v r
        omega

theorem variableBlockDimension_eq_sum (v : ℕ → ℕ) (r : ℕ) :
    variableBlockDimension v r = ∑ k ∈ Finset.range r, v k := by
  induction r with
  | zero => simp only [variableBlockDimension, Finset.range_zero, Finset.sum_empty]
  | succ r ih => simp only [variableBlockDimension, ih, Finset.sum_range_succ]

def VariableBlockSamples (Ω : Type*) (v : ℕ → ℕ) : ℕ → Type _
  | 0 => Ω
  | r + 1 => VariableBlockSamples Ω v r × (Fin (v r) → Fin (v r) → ℝ)

instance variableBlockSamplesMeasurableSpace (Ω : Type*) [MeasurableSpace Ω] (v : ℕ → ℕ) (r : ℕ) :
    MeasurableSpace (VariableBlockSamples Ω v r) := by
  induction r with
  | zero => exact inferInstanceAs (MeasurableSpace Ω)
  | succ r ih =>
      letI := ih
      exact inferInstanceAs (MeasurableSpace (VariableBlockSamples Ω v r × (Fin (v r) → Fin (v r) → ℝ)))

def variableOutside {Ω : Type*} (v : ℕ → ℕ) : (r : ℕ) → VariableBlockSamples Ω v r → Ω
  | 0, x => x
  | r + 1, x => variableOutside v r x.1

theorem variableOutside_measurable {Ω : Type*} [MeasurableSpace Ω] (v : ℕ → ℕ) (r : ℕ) :
    Measurable (variableOutside (Ω := Ω) v r) := by
  induction r with
  | zero => exact measurable_id
  | succ r ih => exact ih.comp measurable_fst

def originalVariableBlockLaw {F Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (laws : F → RealEntryLaw) (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) :
    (r : ℕ) → Measure (VariableBlockSamples Ω v r)
  | 0 => μ
  | r + 1 => (originalVariableBlockLaw μ laws v tags r).prod
      (Measure.pi (fun i : Fin (v r) => Measure.pi (fun j => (laws (tags r i j)).law)))

instance originalVariableBlockLaw_isProbabilityMeasure {F Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (laws : F → RealEntryLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ) :
    IsProbabilityMeasure (originalVariableBlockLaw μ laws v tags r) := by
  induction r with
  | zero => exact inferInstanceAs (IsProbabilityMeasure μ)
  | succ r ih =>
      letI := ih
      change IsProbabilityMeasure ((originalVariableBlockLaw μ laws v tags r).prod _)
      infer_instance

theorem variableOutside_measurePreserving {F Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (laws : F → RealEntryLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ) :
    MeasurePreserving (variableOutside v r) (originalVariableBlockLaw μ laws v tags r) μ := by
  induction r with
  | zero => exact MeasurePreserving.id μ
  | succ r ih => exact ih.comp measurePreserving_fst

end PeriodicBands
