module

public import NHBandPoisson.OpenPathCompensatedCenteredTail

/-! A small translation cannot carry the exterior of the larger cube
into the smaller comparison cube. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem setIntegral_openPathIncrementCube_compl_translate_le {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hI : Integrable f) (hf : ∀ x, 0 ≤ f x) {T : ℝ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, |v i| ≤ T) :
    (∫ x in (openPathIncrementCube n (2 * T))ᶜ, f (x + v)) ≤
      ∫ x in (openPathIncrementCube n T)ᶜ, f x := by
  let X := Fin (n + 1) → ℝ
  let U := (openPathIncrementCube n (2 * T))ᶜ
  let V := (openPathIncrementCube n T)ᶜ
  let g (x : X) := f (x + v)
  let d := V.indicator f
  have hU : MeasurableSet U := (measurableSet_openPathIncrementCube _ _).compl
  have hV : MeasurableSet V := (measurableSet_openPathIncrementCube _ _).compl
  have hg : Integrable g := (measurePreserving_add_right (volume : Measure X) v).integrable_comp_of_integrable hI
  have hd : Integrable d := hI.indicator hV
  have hTd : Integrable (fun x ↦ d (x + v)) :=
    (measurePreserving_add_right (volume : Measure X) v).integrable_comp_of_integrable hd
  have hP (x : X) (hx : x ∈ U) : x + v ∈ V := by
    intro h
    apply hx
    apply mem_openPathIncrementCube.mpr
    intro i
    have h₁ := mem_openPathIncrementCube.mp h i
    have he : x i = (x + v) i - v i := by change x i = (x i + v i) - v i; ring
    have h := (abs_sub ((x + v) i) (v i)).trans (add_le_add h₁ (hv i))
    rw [← he] at h
    exact h.trans_eq (by ring)
  change (∫ x in U, g x) ≤ ∫ x in V, f x
  rw [← integral_indicator hU, ← integral_indicator hV]
  change (∫ x, U.indicator g x) ≤ ∫ x, d x
  rw [← integral_add_right_eq_self d v]
  apply integral_mono (hg.indicator hU) hTd
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    change g x ≤ V.indicator f (x + v)
    rw [indicator_of_mem (hP x hx)]
  · rw [indicator_of_notMem hx]
    change 0 ≤ V.indicator f (x + v)
    exact indicator_nonneg (fun x _ ↦ hf x) _

end NHBandPoisson
