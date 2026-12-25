module

public import NHBandPoisson.PoissonCategoricalVariation
public import NHBandPoisson.ProductProbabilityVariation
public import NHBandPoisson.PlanarPoissonIndependentWindowCounts

/-! Total variation bounds for sums of independent count vectors,
using one-hit intensities and a separate multiple-hit error. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J]

theorem integral_poissonCountVectorLaw_laplace (ρ : I→ℝ≥0) (t : I→ℝ) :
    (∫ k : I→ℕ,Real.exp (-(∑ i,t i*(k i:ℝ))) ∂poissonCountVectorLaw ρ)=
      Real.exp (∑ i,(ρ i:ℝ)*(Real.exp (-t i)-1)) := by
  have he (k : I→ℕ) : Real.exp (-(∑ i,t i*(k i:ℝ)))=∏ i,(Real.exp (-t i))^(k i) := by
    simp_rw [← Real.exp_nat_mul,mul_neg,mul_comm (t _) (_:ℝ)]
    rw [← Real.exp_sum,Finset.sum_neg_distrib]
  simp_rw [he]
  unfold poissonCountVectorLaw
  rw [integral_fintype_prod_eq_prod (fun i (k : ℕ) ↦ (Real.exp (-t i))^k)]
  simp_rw [PlanarPoissonWindow.integral_poisson_pow]
  rw [← Real.exp_sum]

/-- Sum the box count vectors coordinatewise. -/
def sumCountVectors (x : J→I→ℕ) (i : I) : ℕ :=
  ∑ j,x j i

theorem poissonCountVectorLaw_superposition (ρ : J→I→ℝ≥0) :
    (Measure.pi (fun j ↦ poissonCountVectorLaw (ρ j))).map sumCountVectors=
      poissonCountVectorLaw (fun i ↦ ∑ j,ρ j i) := by
  let μ := Measure.pi (fun j ↦ poissonCountVectorLaw (ρ j))
  let M := μ.map (sumCountVectors (I:=I) (J:=J))
  have hSum : Measurable (sumCountVectors (I:=I) (J:=J)) := Measurable.of_discrete
  let : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff hSum.aemeasurable).mpr inferInstance
  change M=_
  apply measure_eq_of_countVectorLaplace
  intro a
  let t (i : I) := (a i:ℝ)
  let F (k : I→ℕ) := Real.exp (-(∑ i,t i*(k i:ℝ)))
  have hF : Measurable F := Measurable.of_discrete
  change (∫ k,F k ∂μ.map sumCountVectors)=∫ k,F k ∂poissonCountVectorLaw (fun i ↦ ∑ j,ρ j i)
  rw [integral_map hSum.aemeasurable hF.aestronglyMeasurable]
  have he (x : J→I→ℕ) : F (sumCountVectors x)=∏ j,F (x j) := by
    unfold F
    rw [← Real.exp_sum]
    apply congrArg Real.exp
    rw [Finset.sum_neg_distrib]
    apply congrArg Neg.neg
    unfold sumCountVectors
    simp only [Nat.cast_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [he]
  unfold μ
  rw [integral_fintype_prod_eq_prod (fun (_ : J) (k : I→ℕ) ↦ F k)]
  unfold F
  simp_rw [integral_poissonCountVectorLaw_laplace]
  rw [← Real.exp_sum]
  congr 1
  simp only [NNReal.coe_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem abs_independentCategoricalCountSum_sub_poisson_le
    (μ : J→Measure (I→ℕ)) [∀ j,IsProbabilityMeasure (μ j)] (ρ : J→I→ℝ≥0)
    (hSupport : ∀ j,μ j (atMostOneCountSupport I)ᶜ=0)
    (hMass : ∀ j i,(μ j).real {unitCountVector i}=(ρ j i:ℝ)) (S : Set (I→ℕ)) :
    |((Measure.pi μ).map sumCountVectors).real S-
      (poissonCountVectorLaw (fun i ↦ ∑ j,ρ j i)).real S|≤∑ j,(∑ i,(ρ j i:ℝ))^2 := by
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hM : Measurable (sumCountVectors (I:=I) (J:=J)) := Measurable.of_discrete
  rw [← poissonCountVectorLaw_superposition ρ,measureReal_def,measureReal_def,
    Measure.map_apply hM hS,Measure.map_apply hM hS]
  exact abs_pi_measureReal_sub_le_sum μ (fun j ↦ poissonCountVectorLaw (ρ j)) _
    (fun j U _ ↦ abs_categoricalCountLaw_sub_poisson_le (μ j) (ρ j) (hSupport j) (hMass j) U) (hM hS)

/-- Delete a box's count vector when its total count exceeds one. -/
noncomputable def truncateCountVector (k : I→ℕ) : I→ℕ := by
  classical
  exact if k∈atMostOneCountSupport I then k else 0

private theorem truncateCountVector_mem_support (k : I→ℕ) :
    truncateCountVector k∈atMostOneCountSupport I := by
  classical
  by_cases h : k∈atMostOneCountSupport I
  · simpa only [truncateCountVector,ite_eq_left h] using h
  · rw [truncateCountVector,ite_eq_right h]
    exact mem_insert _ _

private theorem truncateCountVector_preimage_unit (i : I) :
    truncateCountVector ⁻¹' {unitCountVector i}=({unitCountVector i}:Set (I→ℕ)) := by
  classical
  ext k
  change truncateCountVector k=unitCountVector i ↔ k=unitCountVector i
  have hs : unitCountVector i∈atMostOneCountSupport I :=
    mem_insert_of_mem _ (mem_range_self _)
  by_cases hk : k∈atMostOneCountSupport I
  · simp only [truncateCountVector,ite_eq_left hk]
  · have he : k≠unitCountVector i := fun h ↦ hk (h.symm ▸ hs)
    simp only [truncateCountVector,ite_eq_right hk,(unitCountVector_ne_zero i).symm,he]

set_option maxHeartbeats 1200000 in
/-- A quantitative independent-box Poisson approximation for the vector
of total counts. The rates are the sums of the one-hit probabilities. -/
theorem abs_independentCountVectorSum_sub_poisson_le
    (μ : J→Measure (I→ℕ)) [∀ j,IsProbabilityMeasure (μ j)] (S : Set (I→ℕ)) :
    let ρ (j : J) (i : I) := (μ j {unitCountVector i}).toNNReal
    |((Measure.pi μ).map sumCountVectors).real S-
      (poissonCountVectorLaw (fun i ↦ ∑ j,ρ j i)).real S|≤
        ∑ j,((μ j).real (atMostOneCountSupport I)ᶜ+(∑ i,(ρ j i:ℝ))^2) := by
  intro ρ
  let B := (atMostOneCountSupport I)ᶜ
  let μ' (j : J) := (μ j).map truncateCountVector
  let Z (x : J→I→ℕ) (j : J) := truncateCountVector (x j)
  let P := (Measure.pi μ).map sumCountVectors
  let P' := (Measure.pi μ').map sumCountVectors
  let Q := poissonCountVectorLaw (fun i ↦ ∑ j,ρ j i)
  have hZ : Measurable Z := Measurable.of_discrete
  have hTrunc : Measurable (truncateCountVector (I:=I)) := Measurable.of_discrete
  have hSum : Measurable (sumCountVectors (I:=I) (J:=J)) := Measurable.of_discrete
  let : ∀ j,IsProbabilityMeasure (μ' j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff hTrunc.aemeasurable).mpr inferInstance
  have hSupp (j : J) : μ' j B=0 := by
    have hEmpty : truncateCountVector ⁻¹' B=∅ :=
      eq_empty_iff_forall_notMem.mpr (fun k ↦ fun hk ↦ hk (truncateCountVector_mem_support k))
    change ((μ j).map truncateCountVector) B=_
    rw [Measure.map_apply hTrunc B.to_countable.measurableSet,hEmpty,measure_empty]
  have hMass (j : J) (i : I) : (μ' j).real {unitCountVector i}=(ρ j i:ℝ) := by
    change (((μ j).map truncateCountVector) {unitCountVector i}).toReal=_
    rw [Measure.map_apply hTrunc (measurableSet_singleton _),truncateCountVector_preimage_unit]
    rfl
  let U : Set (J→I→ℕ) := ⋃ j,(Function.eval j) ⁻¹' B
  have hArr : (Measure.pi μ).map Z=Measure.pi μ' :=
    Measure.pi_map_pi (fun j ↦ hTrunc.aemeasurable)
  have hP' : P'=(Measure.pi μ).map (sumCountVectors ∘ Z) := by
    change (Measure.pi μ').map sumCountVectors=_
    rw [← hArr,Measure.map_map hSum hZ]
  have h₁ : |P.real S-P'.real S|≤∑ j,(μ j).real B := by
    rw [hP']
    refine (abs_measureReal_map_sub_le_of_agree_outside (Measure.pi μ) hSum (hSum.comp hZ)
      S.to_countable.measurableSet (B:=U) (fun x hx ↦ ?_)).trans ?_
    · have he : Z x=x := by
        funext j
        have hj : x j∈atMostOneCountSupport I := by
          by_contra hb
          exact hx (mem_iUnion.mpr ⟨j,hb⟩)
        simp [Z,truncateCountVector,hj]
      change sumCountVectors x=sumCountVectors (Z x)
      rw [he]
    · have he (j : J) : (Measure.pi μ).real ((Function.eval j) ⁻¹' B)=(μ j).real B :=
        congrArg ENNReal.toReal ((measurePreserving_eval μ j).measure_preimage
          B.to_countable.measurableSet.nullMeasurableSet)
      refine (measureReal_iUnion_fintype_le _).trans_eq ?_
      simp only [he]
  have h₂ : |P'.real S-Q.real S|≤∑ j,(∑ i,(ρ j i:ℝ))^2 :=
    abs_independentCategoricalCountSum_sub_poisson_le μ' ρ hSupp hMass S
  exact ((abs_sub_le _ (P'.real S) _).trans (add_le_add h₁ h₂)).trans_eq (by rw [Finset.sum_add_distrib])

end NHBandPoisson
