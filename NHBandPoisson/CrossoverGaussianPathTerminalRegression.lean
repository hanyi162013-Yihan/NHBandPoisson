module

public import NHBandPoisson.CrossoverGaussianRowPathProjection
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Subtracting the Gaussian regression on the endpoint makes the entire
continuous residual path independent of that endpoint. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Topology BigOperators Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local notation "V" => C(unitInterval,E)
local notation "MP" => C(unitInterval,Matrix I I ℝ)

private local instance : ENNReal.HolderTriple 2 2 1 := by
  constructor
  have h (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hEq : a⁻¹+b⁻¹=c⁻¹) :
      (ENNReal.ofReal a)⁻¹+(ENNReal.ofReal b)⁻¹=(ENNReal.ofReal c)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos ha,← ENNReal.ofReal_inv_of_pos hb,
      ← ENNReal.ofReal_inv_of_pos hc,← ENNReal.ofReal_add (inv_nonneg.mpr ha.le)
        (inv_nonneg.mpr hb.le),hEq]
  simpa using h 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem crossoverMatrixTerminalRegressionPath_endpoint (C : MP) (hC : IsUnit (C 1).det)
    (f : V) : crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient C) f 1=0 := by
  change f 1-WithLp.toLp 2 ((C 1*(C 1)⁻¹) *ᵥ (f 1).ofLp)=0
  rw [Matrix.mul_nonsing_inv _ hC,Matrix.one_mulVec,WithLp.toLp_ofLp,sub_self]

set_option maxHeartbeats 9000000 in
theorem indepFun_crossoverGaussianPathTerminalRegression (P : ProbabilityMeasure V)
    [IsGaussian (P:Measure V)]
    (hMean : ∀ j : I,(∫ f : V,(f 1) j ∂(P:Measure V))=0)
    (hEnd : IsUnit (crossoverMatrixRowEndpointCrossMoment P 1).det) :
    IndepFun (crossoverMatrixTerminalRegressionPath
      (crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment P)))
      (fun f : V ↦ f 1) (P:Measure V) := by
  let μ : Measure V := P
  let C := crossoverMatrixRowEndpointCrossMoment P
  let A := crossoverMatrixTerminalCoefficient C
  let e (t : unitInterval) := ContinuousMap.evalCLM (R:=ℝ) (M:=E) t
  let c (t : unitInterval) (i : I) := (EuclideanSpace.proj i).comp (e t)
  let R := ContinuousLinearMap.id ℝ V-(crossoverGaussianRowDriverPath A).comp (e 1)
  have hR (f : V) : R f=crossoverMatrixTerminalRegressionPath A f := by
    ext t i
    rfl
  change IndepFun (crossoverMatrixTerminalRegressionPath A) (e 1) μ
  rw [← funext hR]
  have hG : HasGaussianLaw (fun f : V ↦ (R f,e 1 f)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun (R.prod (e 1))
  have hLp : MemLp (fun f : V ↦ f) 2 μ := IsGaussian.memLp_two_id
  have hNorm : Integrable (fun f : V ↦ ‖f‖^2) μ :=
    hLp.integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hCoord (t : unitInterval) (i : I) : MemLp (c t i) 2 μ :=
    hLp.continuousLinearMap_comp (c t i)
  have hProducts (t : unitInterval) (i j : I) :
      Integrable (fun f : V ↦ (f t) i*(f 1) j) μ :=
    memLp_one_iff_integrable.mp ((hCoord t i).smul (hCoord 1 j))
  have hPath (j : I) : Integrable (fun f : V ↦ (f 1) j • R f) μ :=
    memLp_one_iff_integrable.mp ((hCoord 1 j).smul (hLp.continuousLinearMap_comp R))
  have hZero (j : I) : (∫ f : V,(f 1) j • R f ∂μ)=0 := by
    ext t i
    change c t i (∫ f : V,(f 1) j • R f ∂μ)=0
    rw [← (c t i).integral_comp_comm (hPath j)]
    have ht : (fun f : V ↦ c t i ((f 1) j • R f))=
        (fun f : V ↦ (f t) i*(f 1) j-∑ l,A t i l*((f 1) l*(f 1) j)) := by
      funext f
      rw [map_smul]
      change (f 1) j*((f t) i-∑ l,A t i l*(f 1) l)=_
      rw [mul_sub,Finset.mul_sum,mul_comm ((f 1) j) ((f t) i)]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [ht,integral_sub (hProducts t i j)
      (integrable_finsetSum _ fun l _ ↦ (hProducts 1 l j).const_mul _),
      integral_finsetSum _ (fun l _ ↦ (hProducts 1 l j).const_mul _)]
    simp only [integral_const_mul]
    change (∫ f : V,(f t) i*(f 1) j ∂(P:Measure V))-
      ∑ l,A t i l*(∫ f : V,(f 1) l*(f 1) j ∂(P:Measure V))=0
    simp_rw [← crossoverMatrixRowEndpointCrossMoment_apply P hNorm]
    change C t i j-(A t*C 1) i j=0
    have hA : A t*C 1=C t := by
      change (C t*(C 1)⁻¹)*C 1=C t
      rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hEnd,Matrix.mul_one]
    rw [hA,sub_self]
  apply hG.indepFun_of_covariance_strongDual
  intro L₁ L₂
  have hX : MemLp (L₁ ∘ R) 2 μ := hLp.continuousLinearMap_comp (L₁.comp R)
  have hOne (j : I) : cov[L₁ ∘ R,c 1 j;μ]=0 := by
    rw [covariance_eq_sub hX (hCoord 1 j)]
    change (∫ f : V,(L₁ ∘ R) f*(f 1) j ∂μ)-
      (∫ f,(L₁ ∘ R) f ∂μ)*(∫ f,(f 1) j ∂μ)=0
    rw [hMean j,mul_zero,sub_zero]
    have h := (L₁.integral_comp_comm (hPath j)).symm
    rw [hZero j,map_zero] at h
    simpa only [Function.comp_apply,map_smul,smul_eq_mul,mul_comm] using h.symm
  let b := EuclideanSpace.basisFun I ℝ
  have hExpand : (L₂ ∘ e 1)=(fun f : V ↦ ∑ j,L₂ (b j)*c 1 j f) := by
    funext f
    have h := congrArg L₂ (b.sum_repr (e 1 f))
    simp only [map_sum,map_smul,smul_eq_mul] at h
    rw [Function.comp_apply,← h]
    apply Finset.sum_congr rfl
    intro j _
    change (c 1 j f)*L₂ (b j)=L₂ (b j)*(c 1 j f)
    exact mul_comm _ _
  rw [hExpand,covariance_fun_sum_right (fun j ↦ (hCoord 1 j).const_mul _) hX]
  simp only [covariance_const_mul_right,hOne,mul_zero,Finset.sum_const_zero]

end NHBandPoisson
