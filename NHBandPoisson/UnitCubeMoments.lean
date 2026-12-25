module

public import NHBandPoisson.PlanarLaplaceConvergence

/-! Mixed nonnegative integer moments determine probability measures
on a finite product of unit intervals. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped CompactlySupported BigOperators

namespace NHBandPoisson

abbrev UnitIntervalCube (I : Type*) := I→Set.Icc (0:ℝ) 1

variable {I : Type*} [Fintype I]

private noncomputable def unitCubeMonomial (a : I→ℕ) : C(UnitIntervalCube I,ℝ) :=
  ⟨fun x ↦ ∏ i,(x i:ℝ)^(a i),continuous_finsetProd _ fun i _ ↦
    (continuous_subtype_val.comp (continuous_apply i)).pow (a i)⟩

private theorem unitCubeMonomial_zero : unitCubeMonomial (0 : I→ℕ)=1 := by
  ext x
  simp [unitCubeMonomial]

private theorem unitCubeMonomial_add (a b : I→ℕ) :
    unitCubeMonomial (a+b)=unitCubeMonomial a*unitCubeMonomial b := by
  ext x
  simp [unitCubeMonomial,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

private noncomputable def unitCubeMonomialAlgebra : Subalgebra ℝ C(UnitIntervalCube I,ℝ) where
  carrier := Submodule.span ℝ (range (unitCubeMonomial (I:=I)))
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  one_mem' := (unitCubeMonomial_zero (I:=I)) ▸ Submodule.subset_span (mem_range_self 0)
  mul_mem' := by
    intro f g hf hg
    refine Submodule.span_induction₂ (p:=fun f g _ _ ↦
      f*g∈Submodule.span ℝ (range (unitCubeMonomial (I:=I)))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      rw [← unitCubeMonomial_add]
      exact Submodule.subset_span (mem_range_self _)
    · intro a ha
      rw [zero_mul]
      exact Submodule.zero_mem _
    · intro a ha
      rw [mul_zero]
      exact Submodule.zero_mem _
    · intro a b c ha hb hc hab hbc
      rw [add_mul]
      exact Submodule.add_mem _ hab hbc
    · intro a b c ha hb hc hab hac
      rw [mul_add]
      exact Submodule.add_mem _ hab hac
    · intro r a b ha hb hab
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r hab
    · intro r a b ha hb hab
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r hab
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one,← unitCubeMonomial_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))

private theorem unitCubeMonomialAlgebra_separatesPoints :
    (unitCubeMonomialAlgebra (I:=I)).SeparatesPoints := by
  classical
  intro x y h
  obtain ⟨i,hi⟩ : ∃ i,(x i:ℝ)≠(y i:ℝ) := by
    by_contra! he
    exact h (funext fun i ↦ Subtype.ext (he i))
  let a : I→ℕ := Pi.single i 1
  have hEval (z : UnitIntervalCube I) : unitCubeMonomial a z=(z i:ℝ) := by
    change (∏ j,(z j:ℝ)^(a j))=(z i:ℝ)
    rw [Finset.prod_eq_single i]
    · simp [a]
    · intro j _ hj
      simp [a,Pi.single_eq_of_ne hj]
    · simp
  refine ⟨unitCubeMonomial a,⟨unitCubeMonomial a,Submodule.subset_span (mem_range_self a),rfl⟩,?_⟩
  rwa [hEval,hEval]

private theorem integrable_unitCubeContinuous (μ : Measure (UnitIntervalCube I)) [IsProbabilityMeasure μ]
    (f : C(UnitIntervalCube I,ℝ)) : Integrable f μ :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ f.norm_coe_le_norm)

private theorem abs_integral_unitCubeContinuous_sub_le
    (μ : Measure (UnitIntervalCube I)) [IsProbabilityMeasure μ]
    (f g : C(UnitIntervalCube I,ℝ)) : |(∫ x,f x ∂μ)-(∫ x,g x ∂μ)|≤‖f-g‖ := by
  rw [← integral_sub (integrable_unitCubeContinuous μ f) (integrable_unitCubeContinuous μ g),← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono (integrable_unitCubeContinuous μ (f-g)).norm (integrable_const ‖f-g‖)
    (fun x ↦ (f-g).norm_coe_le_norm x)).trans_eq ?_
  simp

theorem measure_eq_of_unitCube_monomial_integrals
    (μ ν : Measure (UnitIntervalCube I)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ a : I→ℕ,(∫ x,∏ i,(x i:ℝ)^(a i) ∂μ)=∫ x,∏ i,(x i:ℝ)^(a i) ∂ν) :
    μ=ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let F := f.toContinuousMap
  change (∫ x,F x ∂μ)=∫ x,F x ∂ν
  have hAlg (g : C(UnitIntervalCube I,ℝ)) (hg : g∈(unitCubeMonomialAlgebra (I:=I))) :
      (∫ x,g x ∂μ)=∫ x,g x ∂ν := by
    change g∈Submodule.span ℝ (range (unitCubeMonomial (I:=I))) at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨a,rfl⟩ := hg
      exact h a
    | zero => simp
    | add a b ha hb h₁ h₂ =>
      have he (η : Measure (UnitIntervalCube I)) [IsProbabilityMeasure η] :
          (∫ x,(a+b) x ∂η)=(∫ x,a x ∂η)+(∫ x,b x ∂η) :=
        integral_add (integrable_unitCubeContinuous η a) (integrable_unitCubeContinuous η b)
      rw [he,he,h₁,h₂]
    | smul r a ha h₁ =>
      have he (η : Measure (UnitIntervalCube I)) : (∫ x,(r • a) x ∂η)=r*(∫ x,a x ∂η) :=
        integral_const_mul _ _
      rw [he,he,h₁]
  by_contra hn
  let ε : ℝ := |(∫ x,F x ∂μ)-(∫ x,F x ∂ν)|
  have hε : 0<ε := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨⟨G,hG⟩,hFG⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    unitCubeMonomialAlgebra unitCubeMonomialAlgebra_separatesPoints F (ε/3) (by positivity)
  change ‖G-F‖<ε/3 at hFG
  rw [norm_sub_rev] at hFG
  have hμ := abs_integral_unitCubeContinuous_sub_le μ F G
  have hν := abs_integral_unitCubeContinuous_sub_le ν F G
  have he := hAlg G hG
  have hεLe : ε≤|(∫ x,F x ∂μ)-(∫ x,G x ∂μ)|+|(∫ x,F x ∂ν)-(∫ x,G x ∂ν)| := by
    unfold ε
    calc
      _ ≤ |(∫ x,F x ∂μ)-(∫ x,G x ∂μ)|+|(∫ x,G x ∂μ)-(∫ x,F x ∂ν)| := abs_sub_le _ _ _
      _ = _ := by rw [he,abs_sub_comm (∫ x,G x ∂ν) (∫ x,F x ∂ν)]
  linarith

end NHBandPoisson
