module

public import NHBandPoisson.IndependentCountVectorPoissonError

/-! Total variation is bounded by the sum of the absolute rate errors
for a vector of independent Poisson counts. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace NHBandPoisson

private theorem abs_poissonMeasure_real_sub_le_of_le {a b : ℝ≥0} (hab : a≤b) (S : Set ℕ) :
    |(poissonMeasure a).real S-(poissonMeasure b).real S|≤(b:ℝ)-(a:ℝ) := by
  let C := poissonMeasure (b-a)
  let P := (poissonMeasure a).prod C
  let f : ℕ×ℕ→ℕ := Prod.fst
  let g (p : ℕ×ℕ) := p.1+p.2
  let D : Set (ℕ×ℕ) := Prod.snd ⁻¹' ({0}:Set ℕ)ᶜ
  have hf : Measurable f := measurable_fst
  have hg : Measurable g := Measurable.of_discrete
  have hP₁ : P.map f=poissonMeasure a :=
    (measurePreserving_fst (μ:=poissonMeasure a) (ν:=C)).map_eq
  have hP₂ : P.map g=poissonMeasure b := by
    change (poissonMeasure a) ∗ (poissonMeasure (b-a))=_
    rw [poissonMeasure_conv_poissonMeasure,add_tsub_cancel_of_le hab]
  have hD : P.real D=C.real ({0}:Set ℕ)ᶜ :=
    congrArg ENNReal.toReal (((measurePreserving_snd (μ:=poissonMeasure a) (ν:=C))).measure_preimage
      (measurableSet_singleton (0:ℕ)).compl.nullMeasurableSet)
  have hAgree (p : ℕ×ℕ) (hp : p∉D) : f p=g p := by
    have hp₀ : p.2=0 := by
      by_contra h
      exact hp h
    simp [f,g,hp₀]
  have h := abs_measureReal_map_sub_le_of_agree_outside P hf hg S.to_countable.measurableSet hAgree
  rw [hP₁,hP₂,hD] at h
  refine h.trans ?_
  rw [probReal_compl_eq_one_sub (measurableSet_singleton (0:ℕ))]
  unfold C
  rw [poissonMeasure_real_singleton]
  simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,NNReal.coe_sub hab]
  linarith [Real.add_one_le_exp (-((b:ℝ)-(a:ℝ)))]

theorem abs_poissonMeasure_real_sub_le_rate_difference (a b : ℝ≥0) (S : Set ℕ) :
    |(poissonMeasure a).real S-(poissonMeasure b).real S|≤|(a:ℝ)-(b:ℝ)| := by
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (a:ℝ),abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ)≤b from hab))]
    exact abs_poissonMeasure_real_sub_le_of_le hab S
  · rw [abs_sub_comm ((poissonMeasure a).real S),abs_of_nonneg (sub_nonneg.mpr (show (b:ℝ)≤a from hba))]
    exact abs_poissonMeasure_real_sub_le_of_le hba S

variable {I J : Type*} [Fintype I] [Fintype J]

theorem abs_poissonCountVectorLaw_real_sub_le_rate_difference (a b : I→ℝ≥0)
    (S : Set (I→ℕ)) :
    |(poissonCountVectorLaw a).real S-(poissonCountVectorLaw b).real S|≤
      ∑ i,|(a i:ℝ)-(b i:ℝ)| :=
  abs_pi_measureReal_sub_le_sum _ _ _
    (fun i U _ ↦ abs_poissonMeasure_real_sub_le_rate_difference (a i) (b i) U)
    S.to_countable.measurableSet

theorem abs_independentCountVectorSum_sub_targetPoisson_le
    (μ : J→Measure (I→ℕ)) [∀ j,IsProbabilityMeasure (μ j)] (ν : I→ℝ≥0) (S : Set (I→ℕ)) :
    let ρ (j : J) (i : I) := (μ j {unitCountVector i}).toNNReal
    |((Measure.pi μ).map sumCountVectors).real S-(poissonCountVectorLaw ν).real S|≤
      (∑ j,((μ j).real (atMostOneCountSupport I)ᶜ+(∑ i,(ρ j i:ℝ))^2))+
        ∑ i,|((∑ j,ρ j i:ℝ≥0):ℝ)-(ν i:ℝ)| := by
  intro ρ
  exact (abs_sub_le _ ((poissonCountVectorLaw (fun i ↦ ∑ j,ρ j i)).real S) _).trans
    (add_le_add (abs_independentCountVectorSum_sub_poisson_le μ S)
      (abs_poissonCountVectorLaw_real_sub_le_rate_difference _ ν S))

end NHBandPoisson
