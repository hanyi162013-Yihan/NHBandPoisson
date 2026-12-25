module

public import NHBandPoisson.CrossoverCyclicLagTripleLimit
public import NHBandPoisson.CrossoverPositiveQuarticArithmetic

/-! The critical sum over time lags belongs to the same quadratic
rational algebra as the quartic mean. -/

@[expose] public section

open scoped BigOperators QuadraticAlgebra

namespace NHBandPoisson

noncomputable def crossoverCriticalRootRealEvaluation : CrossoverCriticalRootAlgebra→ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt 3,by
    rw [← pow_two,Real.sq_sqrt (by norm_num)]
    norm_num [Algebra.smul_def]⟩

theorem crossoverCriticalRootRealEvaluation_omega :
    crossoverCriticalRootRealEvaluation ω=Real.sqrt 3 := by
  simp [crossoverCriticalRootRealEvaluation,QuadraticAlgebra.lift_apply_apply]

theorem crossoverCriticalRootRealEvaluation_mk (a b : ℚ) :
    crossoverCriticalRootRealEvaluation ⟨a,b⟩=(a:ℝ)+(b:ℝ)*Real.sqrt 3 := by
  simp [crossoverCriticalRootRealEvaluation,QuadraticAlgebra.lift_apply_apply,Algebra.smul_def]

def crossoverCriticalLagArithmetic (d : Fin 3→Fin 3) : CrossoverCriticalRootAlgebra :=
  let r : CrossoverCriticalRootAlgebra := ω-2
  let sumFactors (f : Fin 3→CrossoverCriticalRootAlgebra) :=
    ((List.finRange 3).map f).prod
  sumFactors (fun i ↦ if d i=1 then 1 else r)+
    (sumFactors (fun i ↦ r^(d i).val)+sumFactors (fun i ↦ r^(2-(d i).val)))*⟨1/2,5/18⟩

private theorem inv_crossoverCriticalCubicGeometric :
    (1-(Real.sqrt 3-2)^3)⁻¹=1/2+5*Real.sqrt 3/18 := by
  let s := Real.sqrt 3
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hc : s^3=3*s := by rw [pow_succ,hs]
  have hr : (s-2)^3=15*s-26 := by linear_combination hc-6*hs
  change (1-(s-2)^3)⁻¹=_
  rw [hr]
  have h : (1-(15*s-26))*(1/2+5*s/18)=1 := by
    linear_combination (-25/6)*hs
  exact inv_eq_of_mul_eq_one_right h

theorem crossoverCriticalRootRealEvaluation_lag (d : Fin 3→Fin 3) :
    crossoverCriticalRootRealEvaluation (crossoverCriticalLagArithmetic d)=
      crossoverAdjacentCubicLagFactors (Real.sqrt 3-2) d := by
  unfold crossoverCriticalLagArithmetic crossoverAdjacentCubicLagFactors
  dsimp only
  simp only [← Fin.prod_univ_def,map_add,map_mul,map_sub,map_ofNat,map_prod,map_pow,
    crossoverCriticalRootRealEvaluation_omega,crossoverCriticalRootRealEvaluation_mk,
    div_eq_mul_inv,inv_crossoverCriticalCubicGeometric]
  have h (i : Fin 3) : crossoverCriticalRootRealEvaluation
      (if d i=1 then 1 else (ω-2:CrossoverCriticalRootAlgebra))=
      if d i=1 then (1:ℝ) else Real.sqrt 3-2 := by
    by_cases hi : d i=1
    · simp only [hi,ite_true,map_one]
    · simp only [hi,ite_false,map_sub,map_ofNat,crossoverCriticalRootRealEvaluation_omega]
  rw [show (∏ i,crossoverCriticalRootRealEvaluation
      (if d i=1 then 1 else (ω-2:CrossoverCriticalRootAlgebra)))=
      ∏ i,if d i=1 then (1:ℝ) else Real.sqrt 3-2 from Finset.prod_congr rfl fun i _ ↦ h i]
  ring

end NHBandPoisson
