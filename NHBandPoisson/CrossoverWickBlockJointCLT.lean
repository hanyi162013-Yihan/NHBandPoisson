module

public import NHBandPoisson.CrossoverWickBlockLinear
public import Mathlib.Probability.CramerWold
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Joint convergence of the cubic and linear scores on disjoint
innovation blocks, with a diagonal Gaussian covariance. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Topology ProbabilityTheory Matrix NNReal RealInnerProductSpace

namespace NHBandPoisson

theorem tendstoInDistribution_crossoverGaussianBlockVectorSum {d : ℕ} (hd : 0<d)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : (Fin d → ℝ) → E) (hf : Measurable f)
    (ν : Measure E) [IsProbabilityMeasure ν]
    (h₂ : ∀ v, MemLp (fun x ↦ ⟪f x,v⟫) 2 (crossoverGaussianBlockLaw d))
    (h₀ : ∀ v, (∫ x, ⟪f x,v⟫ ∂crossoverGaussianBlockLaw d)=0)
    (hV : ∀ v, HasLaw (fun x ↦ ⟪x,v⟫)
      (gaussianReal 0 (variance (fun x ↦ ⟪f x,v⟫) (crossoverGaussianBlockLaw d)).toNNReal) ν) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℝ) ↦ (Real.sqrt n)⁻¹ •
      ∑ j ∈ Finset.range n, f (crossoverGaussianBlock d x j))
      atTop (id : E → E) (fun _ ↦ crossoverInfiniteInnovationLaw) ν := by
  let μ := crossoverInfiniteInnovationLaw
  let X (n : ℕ) (x : ℕ → ℝ) := (Real.sqrt n)⁻¹ •
    ∑ j ∈ Finset.range n, f (crossoverGaussianBlock d x j)
  have hX (n : ℕ) : Measurable (X n) :=
    (Finset.measurable_fun_sum _ (fun j _ ↦ hf.comp
      (measurable_pi_iff.mp (measurable_crossoverGaussianBlock d) j))).const_smul _
  apply TendstoInDistribution.of_inner measurable_id.aemeasurable (fun n ↦ (hX n).aemeasurable)
  intro v
  let g (x : Fin d → ℝ) := ⟪f x,v⟫
  have hInner : Continuous (fun x : E ↦ ⟪x,v⟫) := continuous_id.inner continuous_const
  have hgm : Measurable g := hInner.measurable.comp hf
  have hCLT := tendstoInDistribution_crossoverGaussianBlockSum hd g hgm (h₂ v) (h₀ v)
  have hEq (n : ℕ) (x : ℕ → ℝ) :
      ⟪X n x,v⟫ = (Real.sqrt n)⁻¹*∑ j ∈ Finset.range n, g (crossoverGaussianBlock d x j) := by
    simp only [X,real_inner_smul_left,sum_inner,g]
  apply TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (hInner.measurable.comp (hX n)).aemeasurable) (hV v).aemeasurable
  intro t
  have h := hCLT.tendsto_charFun t
  simpa only [← hEq,id_eq,(hV v).map_eq,Measure.map_id,Function.comp_def,g] using h

def crossoverWickBlockJointScore {K : Type*} {d : ℕ}
    (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (w : Fin d → ℝ)
    (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![crossoverWickBlockPolynomial B u c x,crossoverGaussianLinearScore w x]

def crossoverWickBlockJointCovariance {K : Type*} {d : ℕ}
    (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (w : Fin d → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![variance (crossoverWickBlockPolynomial B u c) (crossoverGaussianBlockLaw d),
    variance (crossoverGaussianLinearScore w) (crossoverGaussianBlockLaw d)]

theorem posSemidef_crossoverWickBlockJointCovariance {K : Type*} {d : ℕ}
    (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (w : Fin d → ℝ) :
    (crossoverWickBlockJointCovariance B u c w).PosSemidef := by
  rw [crossoverWickBlockJointCovariance,Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> exact variance_nonneg _ _

theorem tendstoInDistribution_crossoverWickBlockJointSum {K : Type*} {d : ℕ}
    (hd : 0<d) (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (w : Fin d → ℝ) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℝ) ↦ (Real.sqrt n)⁻¹ •
      ∑ j ∈ Finset.range n, crossoverWickBlockJointScore B u c w (crossoverGaussianBlock d x j))
      atTop (id : EuclideanSpace ℝ (Fin 2) → _) (fun _ ↦ crossoverInfiniteInnovationLaw)
      (multivariateGaussian 0 (crossoverWickBlockJointCovariance B u c w)) := by
  let μ := crossoverGaussianBlockLaw d
  let E := EuclideanSpace ℝ (Fin 2)
  let F := crossoverWickBlockJointScore B u c w
  let C := crossoverWickBlockJointCovariance B u c w
  let ν := multivariateGaussian (0 : E) C
  let f := crossoverWickBlockPolynomial B u c
  let g := crossoverGaussianLinearScore w
  have hF : Measurable F := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_crossoverWickBlockPolynomial B u c
    · exact measurable_crossoverGaussianLinearScore w
  have hf : MemLp f 2 μ := memLp_crossoverWickBlockPolynomial_two B u c
  have hg : MemLp g 2 μ := memLp_crossoverGaussianLinearScore_two w
  have hm₁ : (∫ x, f x ∂μ)=0 := integral_crossoverWickBlockPolynomial B u c
  have hm₂ : (∫ x, g x ∂μ)=0 := integral_crossoverGaussianLinearScore w
  have hCov : covariance f g μ=0 := covariance_crossoverWickBlockPolynomial_linear B u c w
  have hEq (v : E) (x : Fin d → ℝ) : ⟪F x,v⟫=v 0*f x+v 1*g x := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fin.sum_univ_two,
      F,crossoverWickBlockJointScore,PiLp.toLp_apply]
    rfl
  have hLp (v : E) : MemLp (fun x ↦ ⟪F x,v⟫) 2 μ := by
    simp_rw [hEq]
    exact (hf.const_smul (v 0)).add (hg.const_smul (v 1))
  have hMean (v : E) : (∫ x, ⟪F x,v⟫ ∂μ)=0 := by
    simp_rw [hEq]
    rw [integral_add ((hf.integrable (by norm_num)).const_mul _) ((hg.integrable (by norm_num)).const_mul _),
      integral_const_mul,integral_const_mul,hm₁,hm₂,mul_zero,mul_zero,add_zero]
  have hPos : C.PosSemidef := posSemidef_crossoverWickBlockJointCovariance B u c w
  have hVar (v : E) : variance (fun x ↦ ⟪F x,v⟫) μ = v ⬝ᵥ C *ᵥ v := by
    simp_rw [hEq]
    change variance ((v 0 • f)+(v 1 • g)) μ = _
    rw [variance_add (hf.const_smul _) (hg.const_smul _),variance_smul,variance_smul]
    change (v 0)^2*variance f μ +
      2*covariance (fun x ↦ v 0*f x) (fun x ↦ v 1*g x) μ+(v 1)^2*variance g μ = _
    simp only [covariance_const_mul_left,covariance_const_mul_right,hCov,mul_zero,add_zero]
    unfold C crossoverWickBlockJointCovariance
    simp only [dotProduct,Fin.sum_univ_two,Matrix.mulVec_diagonal]
    change (v 0)^2*variance f μ+(v 1)^2*variance g μ =
      v 0*(variance f μ*v 0)+v 1*(variance g μ*v 1)
    ring
  refine tendstoInDistribution_crossoverGaussianBlockVectorSum hd F hF ν hLp hMean fun v ↦ ?_
  let l := innerSL ℝ v
  have hl (x : E) : l x=⟪x,v⟫ := by rw [innerSL_apply_apply,real_inner_comm]
  have hm : (∫ x, l x ∂ν)=0 := by
    rw [l.integral_comp_id_comm IsGaussian.integrable_id]
    change l (∫ x, x ∂multivariateGaussian (0 : E) C)=0
    rw [integral_id_multivariateGaussian,map_zero]
  have hv : variance l ν = v ⬝ᵥ C *ᵥ v := by
    change variance (fun x : E ↦ ⟪v,x⟫) ν=_
    rw [← covarianceBilin_self IsGaussian.memLp_two_id]
    exact covarianceBilin_multivariateGaussian hPos v v
  refine ⟨(continuous_id.inner continuous_const).measurable.aemeasurable,?_⟩
  rw [show (fun x : E ↦ ⟪x,v⟫) = (l : E → ℝ) from funext fun x ↦ (hl x).symm,
    IsGaussian.map_eq_gaussianReal l,hm,hv]
  exact congrArg (fun a : ℝ ↦ gaussianReal 0 a.toNNReal) (hVar v).symm

theorem iIndepFun_crossoverWickBlockJointLimit {K : Type*} {d : ℕ}
    (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (w : Fin d → ℝ) :
    iIndepFun (fun i (x : EuclideanSpace ℝ (Fin 2)) ↦ x i)
      (multivariateGaussian 0 (crossoverWickBlockJointCovariance B u c w)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let C := crossoverWickBlockJointCovariance B u c w
  let μ := multivariateGaussian (0 : E) C
  let P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  have hP : HasGaussianLaw (fun (x : E) i ↦ x i) μ :=
    (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun P
  refine hP.iIndepFun_of_covariance_eq_zero fun i j hij ↦ ?_
  rw [covariance_eval_multivariateGaussian (posSemidef_crossoverWickBlockJointCovariance B u c w)]
  exact Matrix.diagonal_apply_ne _ hij

end NHBandPoisson
