module

public import NHBandPoisson.CriticalRingEigenlineCoordinateLimit
public import Mathlib.MeasureTheory.Constructions.Pi

/-! A fixed number of independent factors preserves total variation
convergence with an explicit linear bound in the block length. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace NHBandPoisson

theorem tvDist_pi_fin_le_card_mul {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (m : ℕ) :
    tvDist (Measure.pi (fun _ : Fin m ↦ μ)) (Measure.pi (fun _ : Fin m ↦ ν))≤(m:ℝ)*tvDist μ ν := by
  induction m with
  | zero =>
    have hSame : Measure.pi (fun _ : Fin 0 ↦ μ)=Measure.pi (fun _ : Fin 0 ↦ ν) := by
      congr 1
      funext i
      exact Fin.elim0 i
    rw [hSame,tvDist_self,Nat.cast_zero,zero_mul]
  | succ m ih =>
    let P := Measure.pi (fun _ : Fin m ↦ μ)
    let Q := Measure.pi (fun _ : Fin m ↦ ν)
    let P' := Measure.pi (fun _ : Fin (m+1) ↦ μ)
    let Q' := Measure.pi (fun _ : Fin (m+1) ↦ ν)
    let e : (Fin (m+1)→X) ≃ᵐ X×(Fin m→X) := MeasurableEquiv.piFinSuccAbove (fun _ ↦ X) 0
    have hP : MeasurePreserving e P' (μ.prod P) := measurePreserving_piFinSuccAbove (fun _ ↦ μ) 0
    have hQ : MeasurePreserving e Q' (ν.prod Q) := measurePreserving_piFinSuccAbove (fun _ ↦ ν) 0
    have hEq := (tvDist_map_measurableEquiv P' Q' e).symm
    rw [hP.map_eq,hQ.map_eq] at hEq
    change tvDist P' Q'≤_
    rw [hEq]
    calc
      _ ≤ tvDist (μ.prod P) (ν.prod P)+tvDist (ν.prod P) (ν.prod Q) := tvDist_triangle _ _ _
      _ = tvDist μ ν+tvDist P Q := by
        rw [tvDist_prod_right_eq_of_probability,tvDist_prod_left_eq_of_probability]
      _ ≤ tvDist μ ν+(m:ℝ)*tvDist μ ν := add_le_add le_rfl ih
      _ = _ := by push_cast; ring

theorem tendsto_tvDist_pi_fin_of_tvDist {X : Type*} [MeasurableSpace X]
    (μ : ℕ→Measure X) (ν : Measure X) [∀ n,IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (h : Tendsto (fun n ↦ tvDist (μ n) ν) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n ↦ tvDist (Measure.pi (fun _ : Fin m ↦ μ n)) (Measure.pi (fun _ : Fin m ↦ ν))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ tvDist_pi_fin_le_card_mul (μ n) ν m) ?_
  simpa only [mul_zero] using h.const_mul (m:ℝ)

end NHBandPoisson
