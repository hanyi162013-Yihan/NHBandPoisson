module

public import NHBandPoisson.CrossoverBrownianDriverCovariance

/-! On an ordered disjoint mesh the endpoint covariance is the sum of
the interval lengths times the products of the weights. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem covariance_crossoverBrownianFreeDriver_increment {T : ℝ} (hT : 0≤T)
    (a b c d : unitInterval) :
    cov[fun f : P ↦ f b-f a,fun f ↦ f d-f c;(crossoverBrownianFreeDriverLaw T:Measure P)] =
      T*(min (b:ℝ) d-min (b:ℝ) c-min (a:ℝ) d+min (a:ℝ) c) := by
  rw [covariance_fun_sub_fun_sub (memLp_crossoverBrownianFreeDriver_eval T b)
    (memLp_crossoverBrownianFreeDriver_eval T a) (memLp_crossoverBrownianFreeDriver_eval T d)
    (memLp_crossoverBrownianFreeDriver_eval T c)]
  simp only [covariance_crossoverBrownianFreeDriver_eval hT]
  ring

theorem covariance_crossoverBrownianFreeDriver_disjoint_increments {T : ℝ} (hT : 0≤T)
    {a b c d : unitInterval} (hab : a≤b) (hcd : c≤d) (h : b≤c ∨ d≤a) :
    cov[fun f : P ↦ f b-f a,fun f ↦ f d-f c;(crossoverBrownianFreeDriverLaw T:Measure P)]=0 := by
  rcases h with hbc | hda
  · rw [covariance_crossoverBrownianFreeDriver_increment hT,
      min_eq_left (show (b:ℝ)≤d from hbc.trans hcd),min_eq_left (show (b:ℝ)≤c from hbc),
      min_eq_left (show (a:ℝ)≤d from hab.trans (hbc.trans hcd)),
      min_eq_left (show (a:ℝ)≤c from hab.trans hbc)]
    ring
  · rw [covariance_comm]
    rw [covariance_crossoverBrownianFreeDriver_increment hT,
      min_eq_left (show (d:ℝ)≤b from hda.trans hab),min_eq_left (show (d:ℝ)≤a from hda),
      min_eq_left (show (c:ℝ)≤b from hcd.trans (hda.trans hab)),
      min_eq_left (show (c:ℝ)≤a from hcd.trans hda)]
    ring

theorem memLp_crossoverBrownianFreeDriver_mesh_endpoint (T : ℝ)
    {J : Type*} [Fintype J] (a b : J→unitInterval) (w : J→ℝ) :
    MemLp (fun f : P ↦ crossoverWeightedMeshPath a b w f 1) 2
      (crossoverBrownianFreeDriverLaw T:Measure P) := by
  simp_rw [crossoverWeightedMeshPath_apply,smul_eq_mul]
  apply memLp_finsetSum
  intro j _
  exact ((memLp_crossoverBrownianFreeDriver_eval T _).sub
    (memLp_crossoverBrownianFreeDriver_eval T _)).const_mul _

theorem covariance_crossoverBrownianFreeDriver_mesh_endpoint {T : ℝ} (hT : 0≤T)
    {J : Type*} [Fintype J] (a b : J→unitInterval) (w v : J→ℝ) (hab : ∀ j,a j≤b j)
    (hDisjoint : Pairwise (fun i j ↦ b i≤a j∨b j≤a i)) :
    cov[fun f : P ↦ crossoverWeightedMeshPath a b w f 1,
      fun f ↦ crossoverWeightedMeshPath a b v f 1;(crossoverBrownianFreeDriverLaw T:Measure P)] =
        T*(∑ j,((b j:ℝ)-(a j:ℝ))*w j*v j) := by
  classical
  let μ : Measure P := crossoverBrownianFreeDriverLaw T
  let Δ (j : J) (f : P) := f (b j)-f (a j)
  let U (c : J→ℝ) (j : J) (f : P) := c j*Δ j f
  have hU (c : J→ℝ) (j : J) : MemLp (U c j) 2 μ :=
    ((memLp_crossoverBrownianFreeDriver_eval T _).sub
      (memLp_crossoverBrownianFreeDriver_eval T _)).const_mul _
  have hRead (c : J→ℝ) (f : P) : crossoverWeightedMeshPath a b c f 1=∑ j,U c j f := by
    rw [crossoverWeightedMeshPath_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [min_eq_right (show (b j)≤1 from (b j).2.2),
      min_eq_right (show (a j)≤1 from (a j).2.2)]
    rfl
  have hSame (i : J) : covariance (Δ i) (Δ i) μ=T*((b i:ℝ)-(a i:ℝ)) := by
    rw [covariance_crossoverBrownianFreeDriver_increment hT,min_self,min_self,
      min_eq_right (show (a i:ℝ)≤b i from hab i),min_eq_left (show (a i:ℝ)≤b i from hab i)]
    ring
  have hOff (i j : J) (hij : i≠j) : covariance (Δ i) (Δ j) μ=0 :=
    covariance_crossoverBrownianFreeDriver_disjoint_increments hT (hab i) (hab j) (hDisjoint hij)
  simp_rw [hRead]
  rw [covariance_fun_sum_fun_sum (hU w) (hU v),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [show covariance (U w i) (U v i) μ=w i*(v i*covariance (Δ i) (Δ i) μ) from by
      simp only [U,covariance_const_mul_left,covariance_const_mul_right]
      ring,hSame]
    ring
  · intro j _ hji
    simp only [U,covariance_const_mul_left,covariance_const_mul_right,hOff i j hji.symm,mul_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

end NHBandPoisson
