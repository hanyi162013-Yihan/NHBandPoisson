module

public import PeriodicBands.ComplexGaussianFrameLaw
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The actual finite product law splits into its chronological past and last column -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem finite_column_init_last_measurePreserving {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun v : Fin (n + 1) → E => (Fin.init v, v (Fin.last n)))
      (Measure.pi (fun _ : Fin (n + 1) => ν)) ((Measure.pi (fun _ : Fin n => ν)).prod ν) := by
  have h := (Measure.measurePreserving_swap (μ := ν) (ν := Measure.pi (fun _ : Fin n => ν))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n))
  convert h using 1
  funext v
  change (Fin.init v, v (Fin.last n)) = ((fun j => v ((Fin.last n).succAbove j)), v (Fin.last n))
  simp only [Fin.succAbove_last]
  rfl

theorem finite_column_snoc_measurePreserving {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → E) × E => Fin.snoc p.1 p.2)
      ((Measure.pi (fun _ : Fin n => ν)).prod ν) (Measure.pi (fun _ : Fin (n + 1) => ν)) := by
  let e : (Fin (n + 1) → E) ≃ᵐ ((Fin n → E) × E) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) (Fin.last n)).trans
      (MeasurableEquiv.prodComm)
  have h : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => ν))
      ((Measure.pi (fun _ : Fin n => ν)).prod ν) := by
    convert finite_column_init_last_measurePreserving ν n using 1
    funext v
    change ((fun j => v ((Fin.last n).succAbove j)), v (Fin.last n)) = (Fin.init v, v (Fin.last n))
    simp only [Fin.succAbove_last]
    rfl
  have hInv := MeasurePreserving.symm e h
  convert hInv using 1
  funext p
  apply e.injective
  rw [e.apply_symm_apply]
  change ((fun j => (Fin.snoc p.1 p.2 : Fin (n + 1) → E) ((Fin.last n).succAbove j)), (Fin.snoc p.1 p.2 : Fin (n + 1) → E) (Fin.last n)) = p
  simp only [Fin.succAbove_last, Fin.snoc_castSucc, Fin.snoc_last]

end PeriodicBands
