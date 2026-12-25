module

public import PeriodicBands.OriginalRectangularNoise
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Concrete nested sampling of independent dense diagonal blocks

All block entries have their original nonidentical law. Outside data are
sampled first and every new square is sampled independently afterward.
The equal-width construction will support a finite-prefix induction.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def CoarseBlockIndex (w : ℕ) : ℕ → Type
  | 0 => Fin 0
  | r + 1 => CoarseBlockIndex w r ⊕ Fin w

instance coarseBlockIndexFintype (w r : ℕ) : Fintype (CoarseBlockIndex w r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype (Fin 0))
  | succ r ih =>
      letI := ih
      exact inferInstanceAs (Fintype (CoarseBlockIndex w r ⊕ Fin w))

instance coarseBlockIndexDecidableEq (w r : ℕ) : DecidableEq (CoarseBlockIndex w r) := by
  induction r with
  | zero => exact inferInstanceAs (DecidableEq (Fin 0))
  | succ r ih =>
      letI := ih
      exact inferInstanceAs (DecidableEq (CoarseBlockIndex w r ⊕ Fin w))

theorem coarseBlockIndex_card (w r : ℕ) : Fintype.card (CoarseBlockIndex w r) = r * w := by
  induction r with
  | zero => simp only [CoarseBlockIndex, Fintype.card_fin, zero_mul]
  | succ r ih =>
      change Fintype.card (CoarseBlockIndex w r ⊕ Fin w) = (r + 1) * w
      rw [Fintype.card_sum, ih, Fintype.card_fin]
      ring

def CoarseBlockSamples (Ω : Type*) (w : ℕ) : ℕ → Type _
  | 0 => Ω
  | r + 1 => CoarseBlockSamples Ω w r × (Fin w → Fin w → ℝ)

instance coarseBlockSamplesMeasurableSpace (Ω : Type*) [MeasurableSpace Ω] (w r : ℕ) :
    MeasurableSpace (CoarseBlockSamples Ω w r) := by
  induction r with
  | zero => exact inferInstanceAs (MeasurableSpace Ω)
  | succ r ih =>
      letI := ih
      exact inferInstanceAs (MeasurableSpace (CoarseBlockSamples Ω w r × (Fin w → Fin w → ℝ)))

def coarseOutside {Ω : Type*} (w : ℕ) : (r : ℕ) → CoarseBlockSamples Ω w r → Ω
  | 0, x => x
  | r + 1, x => coarseOutside w r x.1

theorem coarseOutside_measurable {Ω : Type*} [MeasurableSpace Ω] (w r : ℕ) :
    Measurable (coarseOutside (Ω := Ω) w r) := by
  induction r with
  | zero => exact measurable_id
  | succ r ih => exact ih.comp measurable_fst

def originalCoarseSampleLaw {F Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (laws : F → RealEntryLaw) (w : ℕ) (tags : ℕ → Fin w → Fin w → F) :
    (r : ℕ) → Measure (CoarseBlockSamples Ω w r)
  | 0 => μ
  | r + 1 => (originalCoarseSampleLaw μ laws w tags r).prod
      (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags r i j)).law)))

instance originalCoarseSampleLaw_isProbabilityMeasure {F Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (laws : F → RealEntryLaw)
    (w : ℕ) (tags : ℕ → Fin w → Fin w → F) (r : ℕ) :
    IsProbabilityMeasure (originalCoarseSampleLaw μ laws w tags r) := by
  induction r with
  | zero => exact inferInstanceAs (IsProbabilityMeasure μ)
  | succ r ih =>
      letI := ih
      change IsProbabilityMeasure ((originalCoarseSampleLaw μ laws w tags r).prod _)
      infer_instance

theorem coarseOutside_measurePreserving {F Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (laws : F → RealEntryLaw)
    (w : ℕ) (tags : ℕ → Fin w → Fin w → F) (r : ℕ) :
    MeasurePreserving (coarseOutside w r) (originalCoarseSampleLaw μ laws w tags r) μ := by
  induction r with
  | zero => exact MeasurePreserving.id μ
  | succ r ih => exact ih.comp measurePreserving_fst

end PeriodicBands
