module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! The first two moments of the Gaussian Euler increment give the
trace of the quadratic jet and its diagonal drift term. -/

@[expose] public noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ProbabilityTheory ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

def crossoverGaussianEulerVector (ε : ℝ) (b x : E) : E :=
  ε • x+ε^2 • b

omit [DecidableEq I] in
theorem continuous_crossoverGaussianEulerVector (ε : ℝ) (b : E) :
    Continuous (crossoverGaussianEulerVector ε b) :=
  (continuous_id.const_smul ε).add continuous_const

def crossoverGaussianQuadraticJet (c : ℝ) (a : E) (Q : Matrix I I ℝ) (x : E) : ℝ :=
  c+ (∑ i,a i*x i)+(1/2:ℝ)*(∑ i,∑ j,Q i j*(x i*x j))

private theorem integral_crossoverGaussianEuler_centered (i : I) :
    (∫ x : E,x i ∂multivariateGaussian (0:E) (1:Matrix I I ℝ))=0 := by
  let μ := multivariateGaussian (0:E) (1:Matrix I I ℝ)
  let L : E→L[ℝ]ℝ := EuclideanSpace.proj i
  change (∫ x,L (id x) ∂μ)=0
  rw [L.integral_comp_comm (IsGaussian.integrable_id (μ:=μ))]
  have hm : (∫ x : E,x ∂μ)=0 := integral_id_multivariateGaussian
  rw [show (∫ x : E,id x ∂μ)=0 from hm,map_zero]

private theorem integral_crossoverGaussianEuler_centered_pair (i j : I) :
    (∫ x : E,x i*x j ∂multivariateGaussian (0:E) (1:Matrix I I ℝ))=(1:Matrix I I ℝ) i j := by
  let μ := multivariateGaussian (0:E) (1:Matrix I I ℝ)
  have hLp (i : I) : MemLp (fun x : E ↦ x i) 2 μ := by
    let L : E→L[ℝ]ℝ := EuclideanSpace.proj i
    change MemLp (fun x : E ↦ L (id x)) 2 μ
    exact (IsGaussian.memLp_two_id (μ:=μ)).continuousLinearMap_comp L
  have h := covariance_eval_multivariateGaussian (μ:=(0:E)) (Matrix.PosSemidef.one (n:=I) (R:=ℝ)) i j
  rw [covariance_eq_sub (hLp i) (hLp j),integral_crossoverGaussianEuler_centered,
    integral_crossoverGaussianEuler_centered,zero_mul,sub_zero] at h
  exact h

set_option maxHeartbeats 7500000 in
theorem integrable_and_integral_crossoverGaussianEulerVector_quadraticJet (c ε : ℝ) (a b : E) (Q : Matrix I I ℝ) :
    let μ := multivariateGaussian (0:E) (1:Matrix I I ℝ)
    Integrable (fun x ↦ crossoverGaussianQuadraticJet c a Q (crossoverGaussianEulerVector ε b x)) μ ∧
    (∫ x,crossoverGaussianQuadraticJet c a Q (crossoverGaussianEulerVector ε b x) ∂μ) =
      c+ε^2*((∑ i,a i*b i)+(1/2:ℝ)*Q.trace)+
        (ε^4/2)*(∑ i,∑ j,Q i j*(b i*b j)) := by
  intro μ
  let Z := crossoverGaussianEulerVector ε b
  have hZ (x : E) (i : I) : (Z x) i=ε*x i+ε^2*b i := by
    change (ε • x+ε^2 • b) i=_
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have hLp (i : I) : MemLp (fun x : E ↦ x i) 2 μ := by
    let L : E→L[ℝ]ℝ := EuclideanSpace.proj i
    change MemLp (fun x : E ↦ L (id x)) 2 μ
    exact (IsGaussian.memLp_two_id (μ:=μ)).continuousLinearMap_comp L
  have hL (i : I) : MemLp (fun x : E ↦ (Z x) i) 2 μ := by
    simp_rw [hZ]
    exact ((hLp i).const_mul ε).add (memLp_const _)
  have hZExp (i : I) : (∫ x,(Z x) i ∂μ)=ε^2*b i := by
    simp_rw [hZ]
    rw [integral_add (((hLp i).const_mul ε).integrable (by norm_num)) (integrable_const _),
      integral_const_mul,integral_crossoverGaussianEuler_centered,integral_const,probReal_univ,one_smul, mul_zero,zero_add]
  have hPair (i j : I) : (∫ x,(Z x) i*(Z x) j ∂μ)=
      ε^2*(1:Matrix I I ℝ) i j+ε^4*b i*b j := by
    have hEq (x : E) : (Z x) i*(Z x) j =
        (ε^2*(x i*x j)+(ε^3*b i)*x j)+((ε^3*b j)*x i+ε^4*b i*b j) := by
      rw [hZ,hZ]
      ring
    have h₁ : Integrable (fun x : E ↦ ε^2*(x i*x j)) μ :=
      ((hLp i).integrable_mul (hLp j)).const_mul _
    have h₂ : Integrable (fun x : E ↦ (ε^3*b i)*x j) μ := ((hLp j).integrable (by norm_num)).const_mul _
    have h₃ : Integrable (fun x : E ↦ (ε^3*b j)*x i) μ := ((hLp i).integrable (by norm_num)).const_mul _
    have h₄ : Integrable (fun _ : E ↦ ε^4*b i*b j) μ := integrable_const _
    simp_rw [hEq]
    erw [integral_add (h₁.add h₂) (h₃.add h₄),integral_add h₁ h₂,integral_add h₃ h₄]
    have hP : (∫ x : E,x i*x j ∂μ)=(1:Matrix I I ℝ) i j :=
      integral_crossoverGaussianEuler_centered_pair i j
    have hM (r : I) : (∫ x : E,x r ∂μ)=0 := integral_crossoverGaussianEuler_centered r
    simp only [integral_const_mul,hP,hM,integral_const,probReal_univ,one_smul,mul_zero,zero_add,add_zero]
  let L (x : E) := ∑ i,a i*(Z x) i
  let B (x : E) := ∑ i,∑ j,Q i j*((Z x) i*(Z x) j)
  have hI (i : I) : Integrable (fun x : E ↦ a i*(Z x) i) μ :=
    ((hL i).integrable (by norm_num)).const_mul _
  have hJ (i j : I) : Integrable (fun x : E ↦ Q i j*((Z x) i*(Z x) j)) μ :=
    ((hL i).integrable_mul (hL j)).const_mul _
  have hSum (i : I) : Integrable (fun x : E ↦ ∑ j,Q i j*((Z x) i*(Z x) j)) μ :=
    integrable_finsetSum _ fun j _ ↦ hJ i j
  have hLI : Integrable L μ := integrable_finsetSum _ fun i _ ↦ hI i
  have hBI : Integrable B μ := integrable_finsetSum _ fun i _ ↦ hSum i
  refine ⟨((integrable_const c).add hLI).add (hBI.const_mul (1/2:ℝ)),?_⟩
  change (∫ x,c+L x+(1/2:ℝ)*B x ∂μ)=_
  erw [integral_add ((integrable_const c).add hLI) (hBI.const_mul _),
    integral_add (integrable_const c) hLI,integral_const,probReal_univ,one_smul,integral_const_mul]
  unfold L B
  rw [integral_finsetSum _ (fun i _ ↦ hI i),integral_finsetSum _ (fun i _ ↦ hSum i)]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hJ _ j),integral_const_mul,hZExp,hPair,mul_add,
    Finset.sum_add_distrib]
  have hTrace : (∑ i,∑ j,Q i j*(ε^2*(1:Matrix I I ℝ) i j))=ε^2*Q.trace := by
    rw [Matrix.trace,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [Matrix.one_apply_eq,mul_one,Matrix.diag_apply,mul_comm]
    · intro j _ hij
      rw [Matrix.one_apply_ne hij.symm,mul_zero,mul_zero]
    · simp
  rw [hTrace]
  have hLin : (∑ i,a i*(ε^2*b i))=ε^2*(∑ i,a i*b i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hQuad : (∑ i,∑ j,Q i j*(ε^4*b i*b j))=ε^4*(∑ i,∑ j,Q i j*(b i*b j)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hLin,hQuad]
  ring

end NHBandPoisson
