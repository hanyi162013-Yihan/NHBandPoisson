module

public import NHBandPoisson.GaussianInverseMoment
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Split out the pinned coordinate of a Gaussian row and solve its action. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev RowOffPin (i : J) := {j : J // j ≠ i}

/-- Insert the singled-out value alongside the other row coefficients. -/
def insertPinnedRow (i : J) (p : (RowOffPin i → ℂ) × ℂ) : J → ℂ :=
  fun j ↦ if h : j ≠ i then p.1 ⟨j,h⟩ else p.2

omit [Fintype J] in
theorem continuous_insertPinnedRow (i : J) : Continuous (insertPinnedRow i) := by
  apply continuous_pi
  intro j
  by_cases h : j ≠ i
  · simp only [insertPinnedRow, dite_eq_left h]
    exact (continuous_apply (⟨j,h⟩ : RowOffPin i)).comp continuous_fst
  · simpa only [insertPinnedRow, dite_eq_right h] using continuous_snd

theorem map_prod_insertPinnedRow (σ : ℝ≥0) (i : J) :
    ((Measure.pi (fun _ : RowOffPin i ↦ circularGaussian σ)).prod (circularGaussian σ)).map
      (insertPinnedRow i) = Measure.pi (fun _ : J ↦ circularGaussian σ) := by
  let Q := {j : J // ¬ j ≠ i}
  let : Unique Q := ⟨⟨⟨i,not_not.mpr rfl⟩⟩, fun j ↦ Subtype.ext (not_not.mp j.property)⟩
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J ↦ ℂ) (· ≠ i)
  let g := MeasurableEquiv.piUnique (fun _ : Q ↦ ℂ)
  let f := e.trans ((MeasurableEquiv.refl _).prodCongr g)
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  have he := (measurePreserving_piEquivPiSubtypeProd (fun _ : J ↦ circularGaussian σ) (· ≠ i)).map_eq
  have hg := (measurePreserving_piUnique (fun _ : Q ↦ circularGaussian σ)).map_eq
  have hMap : μ.map f = (Measure.pi (fun _ : RowOffPin i ↦ circularGaussian σ)).prod (circularGaussian σ) := by
    change μ.map (Prod.map id g ∘ e) = _
    rw [← Measure.map_map (measurable_id.prodMap g.measurable) e.measurable, he,
      ← Measure.map_prod_map _ _ measurable_id g.measurable, Measure.map_id, hg]
  have hInv : insertPinnedRow i ∘ f = id := by
    funext x j
    by_cases h : j ≠ i
    · simp only [Function.comp_apply, insertPinnedRow, dite_eq_left h, id_eq]
      rfl
    · have hj : j = i := not_not.mp h
      subst j
      simp only [Function.comp_apply, insertPinnedRow, dite_eq_right (not_not.mpr rfl), id_eq]
      rfl
  rw [← hMap, Measure.map_map (continuous_insertPinnedRow i).measurable f.measurable, hInv,
    Measure.map_id]

/-- The action of the row coordinates away from the pin. -/
noncomputable def gaussianOffPinAction (a : J → ℂ) (i : J) (y : RowOffPin i → ℂ) : ℂ :=
  ∑ j, a j.val * y j

theorem continuous_gaussianOffPinAction (a : J → ℂ) (i : J) :
    Continuous (gaussianOffPinAction a i) :=
  continuous_gaussianRowAction (fun j : RowOffPin i ↦ a j.val)

theorem gaussianRowAction_insertPinnedRow (a : J → ℂ) (i : J) (ha : a i = 1)
    (y : RowOffPin i → ℂ) (s : ℂ) :
    gaussianRowAction a (insertPinnedRow i (y,s)) = gaussianOffPinAction a i y + s := by
  unfold gaussianRowAction
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hm : Finset.univ.erase i = Finset.univ.filter (fun j ↦ j ≠ i) := by ext j; simp
  rw [hm]
  have h := (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun j ↦ j ≠ i)
    (fun j ↦ a j * insertPinnedRow i (y,s) j)).symm
  rw [h]
  have hs (j : RowOffPin i) : insertPinnedRow i (y,s) j.val = y j :=
    dite_eq_left j.property
  have hi : insertPinnedRow i (y,s) i = s := dite_eq_right (not_not.mpr rfl)
  simp [gaussianOffPinAction, hs, hi, ha]

/-- Solve the diagonal coefficient under the prescribed action. -/
noncomputable def solvedGaussianRow (a : J → ℂ) (i : J) (u : ℂ) (y : RowOffPin i → ℂ) : J → ℂ :=
  insertPinnedRow i (y, u - gaussianOffPinAction a i y)

theorem continuous_solvedGaussianRow (a : J → ℂ) (i : J) :
    Continuous (fun p : ℂ × (RowOffPin i → ℂ) ↦ solvedGaussianRow a i p.1 p.2) :=
  (continuous_insertPinnedRow i).comp (continuous_snd.prodMk
    (continuous_fst.sub ((continuous_gaussianOffPinAction a i).comp continuous_snd)))

theorem gaussianRowAction_solvedGaussianRow (a : J → ℂ) (i : J) (ha : a i = 1)
    (u : ℂ) (y : RowOffPin i → ℂ) :
    gaussianRowAction a (solvedGaussianRow a i u y) = u := by
  rw [solvedGaussianRow, gaussianRowAction_insertPinnedRow a i ha]
  ring

end NHBandPoisson
