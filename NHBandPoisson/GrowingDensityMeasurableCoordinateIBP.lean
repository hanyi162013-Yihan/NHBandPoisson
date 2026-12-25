module

public import NHBandPoisson.GrowingDensityPinnedPrefactorDerivative
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Coordinate shifts supply the slice differentiability and
measurability hypotheses of coordinate integration by parts. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem measurable_growingDensityPartialDeriv_of_coordinate {n : ℕ}
    (i : Fin (n+1)) {F : (Fin (n+1)→ℝ)→ℝ} (hF : Measurable F)
    (hDiff : ∀ y,DifferentiableAt ℝ (fun t ↦ F (openPathCoordinateShift y i t)) 0) :
    Measurable (growingDensityPartialDeriv i F) := by
  let G (t : ℝ) (y : Fin (n+1)→ℝ) := t⁻¹*(F (openPathCoordinateShift y i t)-F y)
  have hG (t : ℝ) : Measurable (G t) := by
    have hShift : Measurable (fun y : Fin (n+1)→ℝ ↦ openPathCoordinateShift y i t) := by
      apply measurable_pi_iff.mpr
      intro j
      by_cases hj : j=i
      · subst j
        have hi : Measurable (fun y : Fin (n+1)→ℝ ↦ y i) := measurable_pi_apply i
        simpa only [openPathCoordinateShift_at] using hi.add_const t
      · simpa only [openPathCoordinateShift_off _ _ hj] using
          (measurable_pi_apply j : Measurable (fun y : Fin (n+1)→ℝ ↦ y j))
    exact ((hF.comp hShift).sub hF).const_mul t⁻¹
  refine measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℝ)) hG (tendsto_pi_nhds.mpr ?_)
  intro y
  rw [growingDensityPartialDeriv_eq_coordinate_deriv i F y (hDiff y)]
  have h := (hDiff y).hasDerivAt.tendsto_slope_zero
  simpa only [zero_add,openPathCoordinateShift_zero,smul_eq_mul,G] using h

theorem differentiableAt_growingDensitySlice_of_coordinate {n : ℕ}
    (i : Fin (n+1)) {F : (Fin (n+1)→ℝ)→ℝ}
    (hDiff : ∀ y,DifferentiableAt ℝ (fun t ↦ F (openPathCoordinateShift y i t)) 0) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i
    ∀ y : Fin n→ℝ,∀ t : ℝ,DifferentiableAt ℝ (fun u ↦ F (e.symm (u,y))) t := by
  intro e y t
  have he (s : ℝ) :
      openPathCoordinateShift (e.symm (t,y)) i (s-t)=e.symm (s,y) := by
    ext j
    by_cases hj : j=i
    · subst j
      simp only [openPathCoordinateShift_at,e,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_apply_same]
      ring
    · obtain ⟨j',hj'⟩ := Fin.exists_succAbove_eq hj
      rw [openPathCoordinateShift_off _ _ hj,← hj']
      simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Equiv.coe_fn_mk,Fin.insertNth_apply_succAbove]
  have hF : DifferentiableAt ℝ (fun s ↦ F (openPathCoordinateShift (e.symm (t,y)) i s)) (t-t) := by
    rw [sub_self]
    exact hDiff _
  have hId : DifferentiableAt ℝ (id : ℝ→ℝ) t := differentiableAt_id
  simpa only [Function.comp_def,id_eq,he] using
    hF.comp (f:=fun u : ℝ ↦ u-t) t (hId.sub_const t)

end NHBandPoisson
