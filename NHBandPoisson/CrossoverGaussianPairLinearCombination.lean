module

public import NHBandPoisson.CrossoverGaussianWeightedRows

/-! The linear combination of two independent standard Gaussian
coordinate vectors has the standard law multiplied by its scale. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
local notation "V" => (I→ℝ)

theorem map_crossoverGaussianPair_linearCombination (a b : ℝ) :
    let γ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    (γ.prod γ).map (fun x : V×V ↦ a • x.1+b • x.2)=
      γ.map (fun x : V ↦ Real.sqrt (a^2+b^2) • x) := by
  intro γ
  let A : Fin 2→ℝ := ![a,b]
  let S (x : V×V) := a • x.1+b • x.2
  let e : (Fin 2→V) ≃ᵐ V×V := MeasurableEquiv.finTwoArrow
  have hS : Measurable S := ((continuous_fst.const_smul a).add (continuous_snd.const_smul b)).measurable
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin 2 ↦ γ)) (γ.prod γ) :=
    measurePreserving_finTwoArrow γ
  have hEq : S ∘ e=(fun x : Fin 2→V ↦ ∑ i,A i • x i) := by
    funext x
    rw [Fin.sum_univ_two]
    rfl
  change (γ.prod γ).map S=_
  rw [← he.map_eq,Measure.map_map hS e.measurable,hEq,map_gaussianPi_weightedRows]
  simp [A,Fin.sum_univ_two,γ]

end NHBandPoisson
