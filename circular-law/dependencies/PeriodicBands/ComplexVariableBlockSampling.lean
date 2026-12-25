module

public import PeriodicBands.VariableBlockSampling
public import PeriodicBands.ComplexNoisePolynomialCutoff

public import PeriodicBands.OriginalRectangularNoise
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Original sampling of diagonal blocks with different widths -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def ComplexVariableBlockSamples (Ω : Type*) (v : ℕ → ℕ) : ℕ → Type _
  | 0 => Ω
  | r + 1 => ComplexVariableBlockSamples Ω v r × (Fin (v r) → Fin (v r) → ℂ)

instance complexVariableBlockSamplesMeasurableSpace (Ω : Type*) [MeasurableSpace Ω] (v : ℕ → ℕ) (r : ℕ) :
    MeasurableSpace (ComplexVariableBlockSamples Ω v r) := by
  induction r with
  | zero => exact inferInstanceAs (MeasurableSpace Ω)
  | succ r ih =>
      letI := ih
      exact inferInstanceAs (MeasurableSpace (ComplexVariableBlockSamples Ω v r × (Fin (v r) → Fin (v r) → ℂ)))

def complexVariableOutside {Ω : Type*} (v : ℕ → ℕ) : (r : ℕ) → ComplexVariableBlockSamples Ω v r → Ω
  | 0, x => x
  | r + 1, x => complexVariableOutside v r x.1

theorem complexVariableOutside_measurable {Ω : Type*} [MeasurableSpace Ω] (v : ℕ → ℕ) (r : ℕ) :
    Measurable (complexVariableOutside (Ω := Ω) v r) := by
  induction r with
  | zero => exact measurable_id
  | succ r ih => exact ih.comp measurable_fst

def complexVariableBlockLaw {F Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (laws : F → CenteredUnitLaw) (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) :
    (r : ℕ) → Measure (ComplexVariableBlockSamples Ω v r)
  | 0 => μ
  | r + 1 => (complexVariableBlockLaw μ laws v tags r).prod
      (Measure.pi (fun i : Fin (v r) => Measure.pi (fun j => (laws (tags r i j)).law)))

instance complexVariableBlockLaw_isProbabilityMeasure {F Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (laws : F → CenteredUnitLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ) :
    IsProbabilityMeasure (complexVariableBlockLaw μ laws v tags r) := by
  induction r with
  | zero => exact inferInstanceAs (IsProbabilityMeasure μ)
  | succ r ih =>
      letI := ih
      change IsProbabilityMeasure ((complexVariableBlockLaw μ laws v tags r).prod _)
      infer_instance

theorem complexVariableOutside_measurePreserving {F Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (laws : F → CenteredUnitLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ) :
    MeasurePreserving (complexVariableOutside v r) (complexVariableBlockLaw μ laws v tags r) μ := by
  induction r with
  | zero => exact MeasurePreserving.id μ
  | succ r ih => exact ih.comp measurePreserving_fst

end PeriodicBands
