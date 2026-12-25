module

public import NHBandPoisson.CrossoverBrownianFreeScale
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! The mean of the free diagonal Brownian drivers is independent
of their centered coordinate paths. The assertion is a path-space
statement, obtained from the Gaussian covariance of all linear tests. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory BigOperators

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "I[" k "]" => Fin (k+1)
local notation "E[" k "]" => (I[k]→P)
local notation "D" => StrongDual ℝ P

def crossoverBrownianDriverSum (k : ℕ) : E[k] →L[ℝ] P :=
  ∑ i : I[k], ContinuousLinearMap.proj i

def crossoverBrownianDriverResidual (k : ℕ) : E[k] →L[ℝ] E[k] :=
  ContinuousLinearMap.pi fun i : I[k] ↦
    ContinuousLinearMap.proj i-((k+1:ℕ):ℝ)⁻¹ • crossoverBrownianDriverSum k

theorem indepFun_crossoverBrownianDriverSum_residual_of_isGaussian (k : ℕ) (ρ : Measure P)
    [IsGaussian ρ] :
    IndepFun (crossoverBrownianDriverSum k) (crossoverBrownianDriverResidual k)
      (Measure.pi fun _ : I[k] ↦ ρ) := by
  let μ := Measure.pi (fun _ : I[k] ↦ ρ)
  let S := crossoverBrownianDriverSum k
  let Z := crossoverBrownianDriverResidual k
  have hEval (i : I[k]) : HasGaussianLaw (fun f : E[k] ↦ f i) μ := by
    refine ⟨(measurable_pi_apply i).aemeasurable,?_⟩
    change IsGaussian (μ.map (Function.eval i))
    rw [(measurePreserving_eval (fun _ : I[k] ↦ ρ) i).map_eq]
    infer_instance
  have hInd : iIndepFun (fun i (f : E[k]) ↦ f i) μ :=
    iIndepFun_pi (X:=fun _ : I[k] ↦ id) (fun _ ↦ aemeasurable_id)
  have hGaussian := hInd.hasGaussianLaw hEval
  change HasGaussianLaw (id:E[k]→E[k]) μ at hGaussian
  have hPair : HasGaussianLaw (fun x : E[k] ↦ (S x,Z x)) μ := hGaussian.map (S.prod Z)
  apply hPair.indepFun_of_covariance_strongDual
  intro L R
  let R₀ (i : I[k]) : D := R.comp (ContinuousLinearMap.single ℝ (fun _ : I[k] ↦ P) i)
  let U : D := ∑ i,R₀ i
  let W (i : I[k]) : D := R₀ i-((k+1:ℕ):ℝ)⁻¹ • U
  have hS : (L ∘ S)=(fun x : E[k] ↦ ∑ i,L (x i)) := by
    funext x
    simp [S,crossoverBrownianDriverSum,map_sum]
  have hZ : (R ∘ Z)=(fun x : E[k] ↦ ∑ i,W i (x i)) := by
    funext x
    have hR (y : E[k]) : R y=∑ i,R₀ i (y i) := by
      unfold R₀
      exact (ContinuousLinearMap.sum_comp_single ℝ (fun _ : I[k] ↦ P) R y).symm
    rw [Function.comp_apply,hR]
    simp only [Z,crossoverBrownianDriverResidual,ContinuousLinearMap.pi_apply,
      sub_apply,smul_apply,ContinuousLinearMap.proj_apply,
      map_sub,map_smul,smul_eq_mul,W]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    congr 1
    unfold U crossoverBrownianDriverSum
    simp only [sum_apply,ContinuousLinearMap.proj_apply,map_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hL (i : I[k]) : MemLp (fun f : E[k] ↦ L (f i)) 2 μ := ((hEval i).map L).memLp_two
  have hW (i : I[k]) : MemLp (fun f : E[k] ↦ W i (f i)) 2 μ := ((hEval i).map (W i)).memLp_two
  have hCov (i j : I[k]) :
      cov[(fun f : E[k] ↦ L (f i)),(fun f : E[k] ↦ W j (f j)); μ]=
        if i=j then cov[⇑L,⇑(W j);ρ] else 0 := by
    by_cases hij : i=j
    · subst j
      rw [ite_eq_left rfl]
      have hMap := (measurePreserving_eval (fun _ : I[k] ↦ ρ) i).map_eq
      rw [← hMap,covariance_map (L.continuous.measurable.aestronglyMeasurable)
        ((W i).continuous.measurable.aestronglyMeasurable) (measurable_pi_apply i).aemeasurable]
      rfl
    · rw [ite_eq_right hij]
      exact ((hInd.indepFun hij).comp L.continuous.measurable (W j).continuous.measurable).covariance_eq_zero
        (hL i) (hW j)
  rw [hS,hZ,covariance_fun_sum_fun_sum hL hW]
  simp only [hCov,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hWsum : (∑ i,W i)=0 := by
    unfold W U
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul,
      mul_inv_cancel₀ (by positivity),one_smul,sub_self]
  erw [← covariance_fun_sum_right
    (fun i ↦ (IsGaussian.memLp_two_id (μ:=ρ)).continuousLinearMap_comp (W i))
    ((IsGaussian.memLp_two_id (μ:=ρ)).continuousLinearMap_comp L)]
  simp only [← sum_apply,hWsum,zero_apply]
  exact covariance_zero_right

theorem indepFun_crossoverBrownianDriverSum_residual (k : ℕ) (T : ℝ) :
    IndepFun (crossoverBrownianDriverSum k) (crossoverBrownianDriverResidual k)
      (Measure.pi fun _ : I[k] ↦ (crossoverBrownianFreeDriverLaw T:Measure P)) := by
  let : IsGaussian (crossoverBrownianFreeDriverLaw T:Measure P) :=
    isGaussian_crossoverBrownianFreeDriverLaw T
  exact indepFun_crossoverBrownianDriverSum_residual_of_isGaussian k _

theorem indepFun_crossoverCholeskyDiagonal_bridge_center (k : ℕ) (T : ℝ) :
    IndepFun (crossoverBrownianDriverSum k) (crossoverBrownianDriverResidual k)
      (Measure.pi fun _ : I[k] ↦ (crossoverCholeskyDiagonalBridgeLaw T:Measure P)) := by
  let A : P→L[ℝ]P := (1/2:ℝ) • ContinuousLinearMap.id ℝ P
  let : IsGaussian (crossoverBrownianBridgePathLaw T:Measure P) :=
    isGaussian_crossoverBrownianBridgePathLaw T
  let : IsGaussian (crossoverCholeskyDiagonalBridgeLaw T:Measure P) := by
    rw [crossoverCholeskyDiagonalBridgeLaw,ProbabilityMeasure.toMeasure_map]
    change IsGaussian ((crossoverBrownianBridgePathLaw T:Measure P).map A)
    infer_instance
  exact indepFun_crossoverBrownianDriverSum_residual_of_isGaussian k _

end NHBandPoisson
