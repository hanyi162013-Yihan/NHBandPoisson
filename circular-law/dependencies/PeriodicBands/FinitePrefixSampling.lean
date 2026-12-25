module

public import EllipticLaw.Appendix.IndependentCoordinateMaps
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Revealing a finite independent history and one fresh coordinate -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def finitePrefix {Ω : Type*} {n : ℕ} (x : Fin (n + 1) → Ω) : Fin n → Ω := fun j => x j.castSucc

def prefixLastPair {Ω : Type*} {n : ℕ} (x : Fin (n + 1) → Ω) : (Fin n → Ω) × Ω :=
  (finitePrefix x, x (Fin.last n))

theorem prefixLastPair_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) :
    MeasurePreserving (prefixLastPair (n := n)) (Measure.pi (fun j : Fin (n + 1) => μ j.val))
      ((Measure.pi (fun j : Fin n => μ j.val)).prod (μ n)) := by
  have hSplit := measurePreserving_piFinSuccAbove (fun j : Fin (n + 1) => μ j.val) (Fin.last n)
  simp only [Fin.succAbove_last, Fin.val_castSucc, Fin.val_last] at hSplit
  have h := (Measure.measurePreserving_swap (μ := μ n) (ν := Measure.pi (fun j : Fin n => μ j.val))).comp hSplit
  convert h using 1
  funext x
  apply Prod.ext
  · funext j
    change x j.castSucc = x ((Fin.last n).succAbove j)
    rw [Fin.succAbove_last]
  · rfl

theorem prefixLastPair_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ)
    (f : (Fin n → Ω) × Ω → ℝ) (hf : AEStronglyMeasurable f ((Measure.pi (fun j : Fin n => μ j.val)).prod (μ n))) :
    (∫ x : Fin (n + 1) → Ω, f (prefixLastPair x) ∂Measure.pi (fun j => μ j.val)) =
      ∫ z, f z ∂((Measure.pi (fun j : Fin n => μ j.val)).prod (μ n)) :=
  EllipticLaw.integral_comp_measurePreserving (prefixLastPair_measurePreserving μ n) hf

end PeriodicBands
