module

public import NHBandPoisson.EntryMarginals
public import Mathlib.Probability.Independence.Integration

/-! Factor expectations of observables using disjoint finite groups of
independent entries. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem lintegral_pi_observable_prod {I G X : Type*} {S : G → Type*}
    [Fintype I] [Fintype G] [∀ g, Fintype (S g)] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (E : ∀ g, S g ↪ I)
    (hDisjoint : ∀ g h, g≠h → Disjoint (Set.range (E g)) (Set.range (E h)))
    (f : ∀ g, (S g → X) → ℝ≥0∞) (hf : ∀ g, Measurable (f g)) :
    (∫⁻ x, ∏ g, f g (fun j ↦ x (E g j)) ∂Measure.pi (fun _ : I ↦ μ)) =
      ∏ g, ∫⁻ x, f g x ∂Measure.pi (fun _ : S g ↦ μ) := by
  let ν (g : G) := Measure.pi (fun _ : S g ↦ μ)
  let F (g : G) (y : ∀ g, S g → X) := f g (y g)
  have hF (g : G) : Measurable (F g) := (hf g).comp (measurable_pi_apply g)
  have hI : iIndepFun F (Measure.pi ν) := iIndepFun_pi (fun g ↦ (hf g).aemeasurable)
  calc
    _ = ∫⁻ y, ∏ g, F g y ∂Measure.pi ν :=
      (measurePreserving_pi_disjoint_groups E hDisjoint μ).lintegral_comp
        (Finset.measurable_fun_prod _ fun g _ ↦ hF g)
    _ = ∏ g, ∫⁻ y, F g y ∂Measure.pi ν :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ F hI hF
    _ = _ := Finset.prod_congr rfl fun g _ ↦
      (measurePreserving_eval (μ := ν) g).lintegral_comp (hf g)

theorem lintegral_pi_observable_prod_eq_marginals {I G X : Type*} {S : G → Type*}
    [Fintype I] [Fintype G] [∀ g, Fintype (S g)] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (E : ∀ g, S g ↪ I)
    (hDisjoint : ∀ g h, g≠h → Disjoint (Set.range (E g)) (Set.range (E h)))
    (f : ∀ g, (S g → X) → ℝ≥0∞) (hf : ∀ g, Measurable (f g)) :
    (∫⁻ x, ∏ g, f g (fun j ↦ x (E g j)) ∂Measure.pi (fun _ : I ↦ μ)) =
      ∏ g, ∫⁻ x, f g (fun j ↦ x (E g j)) ∂Measure.pi (fun _ : I ↦ μ) := by
  rw [lintegral_pi_observable_prod μ E hDisjoint f hf]
  exact Finset.prod_congr rfl fun g _ ↦
    ((measurePreserving_pi_restrict_embedding (E g) μ).lintegral_comp (hf g)).symm

theorem lintegral_pi_three_observables {I X : Type*} {U V R : Type u}
    [Fintype I] [Fintype U] [Fintype V] [Fintype R] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (a : U ↪ I) (b : V ↪ I) (c : R ↪ I)
    (hab : Disjoint (Set.range a) (Set.range b)) (hac : Disjoint (Set.range a) (Set.range c))
    (hbc : Disjoint (Set.range b) (Set.range c))
    (f : (U → X) → ℝ≥0∞) (g : (V → X) → ℝ≥0∞) (h : (R → X) → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    let ν := Measure.pi (fun _ : I ↦ μ)
    (∫⁻ x, f (fun j ↦ x (a j))*g (fun j ↦ x (b j))*h (fun j ↦ x (c j)) ∂ν) =
      (∫⁻ x, f (fun j ↦ x (a j)) ∂ν)*(∫⁻ x, g (fun j ↦ x (b j)) ∂ν)*
        (∫⁻ x, h (fun j ↦ x (c j)) ∂ν) := by
  let S : Fin 3 → Type _ := Fin.cases U (Fin.cases V (fun _ ↦ R))
  let E : ∀ i, S i ↪ I := Fin.cases a (Fin.cases b (fun _ ↦ c))
  let F : ∀ i, (S i → X) → ℝ≥0∞ := Fin.cases f (Fin.cases g (fun _ ↦ h))
  let inst : ∀ i, Fintype (S i) := Fin.cases ‹Fintype U› (Fin.cases ‹Fintype V› (fun _ ↦ ‹Fintype R›))
  have hD : ∀ i j, i≠j → Disjoint (Set.range (E i)) (Set.range (E j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact hab
    | exact hac
    | exact hbc
    | exact hab.symm
    | exact hac.symm
    | exact hbc.symm
  have hF : ∀ i, Measurable (F i) := Fin.cases hf (Fin.cases hg (fun _ ↦ hh))
  have he := lintegral_pi_observable_prod_eq_marginals μ E hD F hF
  simp only [Fin.prod_univ_three] at he
  exact he

end NHBandPoisson
