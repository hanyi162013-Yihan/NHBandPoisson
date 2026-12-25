module

public import NHBandPoisson.PoissonOrderedPlanePrefixDensity

/-! A Borel set of finite point configurations is null if every
fiber in one planar coordinate has zero area. -/

@[expose] public noncomputable section

open Function MeasureTheory Set

namespace NHBandPoisson

theorem volume_pi_null_of_coordinateFibers {n : ℕ} (k : Fin (n+1)) {B : Set (Fin (n+1) → ℂ)}
    (hB : MeasurableSet B)
    (hFib : ∀ σ : Fin n → ℂ,
      (volume : Measure ℂ) ((fun w : ℂ ↦
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℂ) k).symm (w,σ)) ⁻¹' B) = 0) :
    (volume : Measure (Fin (n+1) → ℂ)) B = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℂ) k
  let A := e.symm ⁻¹' B
  have hA : MeasurableSet A := e.symm.measurable hB
  have he : MeasurePreserving e (volume : Measure (Fin (n+1) → ℂ))
      ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ volume) k
  have hMap : (volume : Measure (Fin (n+1) → ℂ)) B =
      ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) A := by
    have hPre : e ⁻¹' A = B := by
      ext q
      change e.symm (e q) ∈ B ↔ q ∈ B
      rw [e.symm_apply_apply]
    rw [← he.map_eq, Measure.map_apply e.measurable hA, hPre]
  rw [hMap, Measure.prod_apply_symm hA]
  have hZero (σ : Fin n → ℂ) : (volume : Measure ℂ) ((fun w : ℂ ↦ (w,σ)) ⁻¹' A) = 0 := hFib σ
  simp_rw [hZero,lintegral_zero]

end NHBandPoisson
