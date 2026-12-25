module

public import Mathlib.MeasureTheory.Constructions.Pi

/-! Grouping independent entries along a dependent row index. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators

namespace NHBandPoisson

theorem measurePreserving_piCurry {I : Type*} [Fintype I] {J : I → Type*}
    [∀ i, Fintype (J i)] {X : ∀ i, J i → Type*}
    [∀ i j, MeasurableSpace (X i j)] (μ : ∀ i j, Measure (X i j))
    [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry X) (Measure.pi (fun p : Σ i, J i ↦ μ p.1 p.2))
      (Measure.pi (fun i ↦ Measure.pi (μ i))) := by
  let e := MeasurableEquiv.piCurry X
  let ρ := Measure.pi (fun p : Σ i, J i ↦ μ p.1 p.2)
  let ν := Measure.pi (fun i ↦ Measure.pi (μ i))
  have hMap : ν.map e.symm = ρ := by
    symm
    apply Measure.pi_eq
    intro U hU
    have hPre : e.symm ⁻¹' Set.univ.pi U =
        Set.univ.pi (fun i ↦ Set.univ.pi (fun j ↦ U ⟨i,j⟩)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h i j
        exact h ⟨i,j⟩
      · intro h p
        exact h p.1 p.2
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hU), hPre]
    simp only [ν, Measure.pi_pi]
    exact (Fintype.prod_sigma (fun p : Σ i, J i ↦ μ p.1 p.2 (U p))).symm
  refine ⟨e.measurable, ?_⟩
  change ρ.map e = ν
  rw [← hMap, Measure.map_map e.measurable e.symm.measurable,
    show (e : _ → _) ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]

/-- Currying finite independent coordinates preserves their joint
distribution, also when the common one-coordinate law is infinite. -/
theorem measurePreserving_curry_const {I J E : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.curry I J E) (Measure.pi fun _ : I × J ↦ μ)
      (Measure.pi fun _ : I ↦ Measure.pi fun _ : J ↦ μ) := by
  let e := MeasurableEquiv.curry I J E
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro U hU
  let S (b : I) := Set.univ.pi (fun a : J ↦ U (b,a))
  have hS (b : I) : MeasurableSet (S b) := MeasurableSet.univ_pi (fun a ↦ hU (b,a))
  have hpre : e.symm ⁻¹' (Set.univ.pi U) = Set.univ.pi S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, S]
    constructor
    · intro hx b a
      exact hx (b,a)
    · rintro hx ⟨b,a⟩
      exact hx b a
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hU), hpre, Measure.pi_pi]
  simp only [S, Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : I × J ↦ μ (U p))).symm

end NHBandPoisson
