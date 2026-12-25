module

public import NHBandPoisson.CrossoverPositiveQuarticArithmetic

/-! Evaluating the exact quadratic-algebra computation at the real
root gives the critical positive quartic mean. -/

@[expose] public noncomputable section

open scoped QuadraticAlgebra BigOperators

namespace NHBandPoisson

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

theorem map_crossoverPositiveWordPairArithmetic (f : R→ₐ[ℚ] S) {k : ℕ}
    (v c : R) (a b : Fin 6) (i j h l : Fin k) :
    f (crossoverPositiveWordPairArithmetic v c a b i j h l)=
      crossoverPositiveWordPairArithmetic (f v) (f c) a b i j h l := by
  unfold crossoverPositiveWordPairArithmetic
  by_cases h : crossoverPositiveWordSite a=crossoverPositiveWordSite b <;> simp [h]

theorem map_crossoverPositiveQuarticWordArithmetic (f : R→ₐ[ℚ] S) (k : ℕ)
    (v c : R) (w : Fin 4→Fin 6) (u : Fin 4→Fin k) :
    f (crossoverPositiveQuarticWordArithmetic k v c w u)=
      crossoverPositiveQuarticWordArithmetic k (f v) (f c) w u := by
  simp only [crossoverPositiveQuarticWordArithmetic,map_add,map_mul,map_crossoverPositiveWordPairArithmetic]

theorem map_crossoverPositiveQuarticRankArithmetic (f : R→ₐ[ℚ] S) (k : ℕ) (v c : R) :
    f (crossoverPositiveQuarticRankArithmetic k v c)=crossoverPositiveQuarticRankArithmetic k (f v) (f c) := by
  have h (u : Fin 4→Fin k) :
      f (crossoverPositiveQuarticListArithmetic k v c u)=crossoverPositiveQuarticListArithmetic k (f v) (f c) u := by
    simp only [crossoverPositiveQuarticListArithmetic,map_list_sum,List.map_map,Function.comp_def,
      map_mul,AlgHom.commutes,map_crossoverPositiveQuarticWordArithmetic]
  unfold crossoverPositiveQuarticRankArithmetic
  simp only [map_list_sum,List.map_map,Function.comp_def,h]

theorem re_crossoverPositiveQuarticRankArithmetic (k : ℕ) (v c : ℝ) :
    (crossoverPositiveQuarticRankArithmetic k (v:ℂ) (c:ℂ)).re=
      ∑ u : Fin 4→Fin k,crossoverPositiveQuarticWalkWeight k v c u := by
  rw [crossoverPositiveQuarticRankArithmetic,sum_crossoverFiniteWalkList,Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  unfold crossoverPositiveQuarticListArithmetic crossoverPositiveQuarticWalkWeight
  simp only [crossoverPositiveQuarticWordPairing_eq_arithmetic]
  apply congrArg Complex.re
  have h := sum_crossoverPositiveCriticalWordCoefficient_eq_list 4
    (fun w : Fin 4→Fin 6 ↦ crossoverPositiveQuarticWordArithmetic k (v:ℂ) (c:ℂ) w u)
  simp only [Algebra.smul_def] at h
  exact h.symm

def crossoverCriticalRootEvaluation : CrossoverCriticalRootAlgebra→ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨(Real.sqrt 3:ℂ),by
    rw [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num [Algebra.smul_def]⟩

theorem crossoverCriticalRootEvaluation_omega :
    crossoverCriticalRootEvaluation ω=(Real.sqrt 3:ℂ) := by
  simp [crossoverCriticalRootEvaluation,QuadraticAlgebra.lift_apply_apply]

theorem re_crossoverCriticalRootEvaluation_mk (a b : ℚ) :
    (crossoverCriticalRootEvaluation ⟨a,b⟩).re=(a:ℝ)+(b:ℝ)*Real.sqrt 3 := by
  simp [crossoverCriticalRootEvaluation,QuadraticAlgebra.lift_apply_apply,Algebra.smul_def,Complex.mul_re]

theorem crossoverStationaryQuarticMean_critical_eq_rankArithmetic (k : ℕ) :
    crossoverStationaryQuarticMean k 0=
      (crossoverCriticalRootEvaluation (crossoverPositiveQuarticCriticalRankArithmetic (k+1))).re := by
  rw [crossoverStationaryQuarticMean_critical_eq_walk_sum,
    crossoverPositiveQuarticCriticalRankArithmetic,map_crossoverPositiveQuarticRankArithmetic]
  simp only [map_mul,map_sub,AlgHom.commutes,crossoverCriticalRootEvaluation_omega,map_ofNat]
  have hV : algebraMap ℚ ℂ (3/2)=3/2 := by norm_num
  rw [hV]
  let v := 3*Real.sqrt 3/2
  let c := (Real.sqrt 3-2)*v
  have hV' : (3/2:ℂ)*(Real.sqrt 3:ℂ)=(v:ℂ) := by
    norm_num [v,Complex.ofReal_div,Complex.ofReal_mul]
    ring
  rw [hV']
  change (∑ u : Fin 4→Fin (k+1),crossoverPositiveQuarticWalkWeight (k+1) v c u)=
    (crossoverPositiveQuarticRankArithmetic (k+1) (v:ℂ) ((↑(Real.sqrt 3)-2)*(v:ℂ))).re
  rw [show (↑(Real.sqrt 3)-2)*(v:ℂ)=(c:ℂ) by simp [c,Complex.ofReal_mul,Complex.ofReal_sub]]
  exact (re_crossoverPositiveQuarticRankArithmetic (k+1) v c).symm

end NHBandPoisson
