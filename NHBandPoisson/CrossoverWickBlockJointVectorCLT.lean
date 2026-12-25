module

public import NHBandPoisson.CrossoverWickBlockJointCLT
public import NHBandPoisson.CrossoverGaussianLinearCovariance

/-! The cubic Wick score of an independent Gaussian block converges
jointly with any finite family of orthogonal Gaussian linear scores. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Topology ProbabilityTheory Matrix NNReal RealInnerProductSpace

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "E[" J "]" => EuclideanSpace ℝ (Option J)

def crossoverWickBlockJointVectorScore {K : Type*} {d : ℕ}
    (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (w : J → Fin d → ℝ)
    (x : Fin d → ℝ) : E[J] :=
  toLp 2 (fun i ↦ i.elim (crossoverWickBlockPolynomial B u c x)
    (fun j ↦ crossoverGaussianLinearScore (w j) x))

def crossoverWickBlockJointVectorCovariance {K : Type*} {d : ℕ}
    (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (w : J → Fin d → ℝ) :
    Matrix (Option J) (Option J) ℝ :=
  Matrix.diagonal (fun i ↦ i.elim (variance (crossoverWickBlockPolynomial B u c) (crossoverGaussianBlockLaw d))
    (fun j ↦ ∑ r, (w j r)^2))

omit [Fintype J] in
theorem posSemidef_crossoverWickBlockJointVectorCovariance {K : Type*} {d : ℕ}
    (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (w : J → Fin d → ℝ) :
    (crossoverWickBlockJointVectorCovariance B u c w).PosSemidef := by
  rw [crossoverWickBlockJointVectorCovariance, Matrix.posSemidef_diagonal_iff]
  intro i
  cases i
  · exact variance_nonneg _ _
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [DecidableEq J] in
theorem measurable_crossoverWickBlockJointVectorScore {K : Type*} {d : ℕ}
    (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (w : J → Fin d → ℝ) :
    Measurable (crossoverWickBlockJointVectorScore B u c w) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  cases i
  · exact measurable_crossoverWickBlockPolynomial B u c
  · exact measurable_crossoverGaussianLinearScore _

omit [DecidableEq J] in
private theorem sum_sq_crossover_weightedOrthogonalCoefficients {d : ℕ}
    (w : J → Fin d → ℝ) (v : J → ℝ) (hO : ∀ a b, a ≠ b → (∑ j, w a j * w b j) = 0) :
    (∑ j, (∑ a, v a * w a j)^2) = ∑ a, (v a)^2 * ∑ j, (w a j)^2 := by
  have hs (j : Fin d) : (∑ a, v a * w a j)^2 =
      ∑ a, ∑ b, (v a * v b) * (w a j * w b j) := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_mul_mul_comm _ _ _ _
  simp only [hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single a]
  · simp only [pow_two]
  · intro b _ h
    rw [hO a b h.symm, mul_zero]
  · simp

set_option maxHeartbeats 9600000 in
theorem tendstoInDistribution_crossoverWickBlockJointVectorSum {K : Type*} {d : ℕ}
    (hd : 0 < d) (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (w : J → Fin d → ℝ)
    (hO : ∀ a b, a ≠ b → (∑ j, w a j * w b j) = 0) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℝ) ↦ (Real.sqrt n)⁻¹ •
      ∑ j ∈ Finset.range n, crossoverWickBlockJointVectorScore B u c w (crossoverGaussianBlock d x j))
      atTop (id : E[J] → E[J]) (fun _ ↦ crossoverInfiniteInnovationLaw)
      (multivariateGaussian 0 (crossoverWickBlockJointVectorCovariance B u c w)) := by
  let μ := crossoverGaussianBlockLaw d
  let F := crossoverWickBlockJointVectorScore B u c w
  let C := crossoverWickBlockJointVectorCovariance B u c w
  let ν := multivariateGaussian (0 : E[J]) C
  let f := crossoverWickBlockPolynomial B u c
  let W (v : E[J]) (j : Fin d) := ∑ a : J, v (.some a) * w a j
  let g (v : E[J]) := crossoverGaussianLinearScore (W v)
  have hf : MemLp f 2 μ := memLp_crossoverWickBlockPolynomial_two B u c
  have hg (v : E[J]) : MemLp (g v) 2 μ := memLp_crossoverGaussianLinearScore_two _
  have hm₁ : (∫ x, f x ∂μ) = 0 := integral_crossoverWickBlockPolynomial B u c
  have hm₂ (v : E[J]) : (∫ x, g v x ∂μ) = 0 := integral_crossoverGaussianLinearScore _
  have hCov (v : E[J]) : covariance f (g v) μ = 0 := covariance_crossoverWickBlockPolynomial_linear B u c _
  have hLin (v : E[J]) (x : Fin d → ℝ) : ⟪F x,v⟫ = v none * f x + g v x := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_option,
      F, crossoverWickBlockJointVectorScore, Option.elim_none, Option.elim_some]
    congr 1
    unfold g crossoverGaussianLinearScore W
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hLp (v : E[J]) : MemLp (fun x ↦ ⟪F x,v⟫) 2 μ := by
    simp_rw [hLin]
    exact (hf.const_smul (v none)).add (hg v)
  have hMean (v : E[J]) : (∫ x, ⟪F x,v⟫ ∂μ) = 0 := by
    simp_rw [hLin]
    rw [integral_add ((hf.integrable (by norm_num)).const_mul _) ((hg v).integrable (by norm_num)),
      integral_const_mul, hm₁, hm₂, mul_zero, add_zero]
  have hVar (v : E[J]) : variance (fun x ↦ ⟪F x,v⟫) μ = v ⬝ᵥ C *ᵥ v := by
    simp_rw [hLin]
    change variance ((v none • f) + g v) μ = _
    rw [variance_add (hf.const_smul _) (hg v), variance_smul]
    change (v none)^2 * variance f μ +
      2 * covariance (fun x ↦ v none * f x) (g v) μ + variance (g v) μ = _
    simp only [covariance_const_mul_left, hCov, mul_zero, add_zero]
    rw [show variance (g v) μ = ∑ j, (W v j)^2 from variance_crossoverGaussianLinearScore _,
      sum_sq_crossover_weightedOrthogonalCoefficients w (fun a ↦ v (.some a)) hO]
    simp only [dotProduct, C, crossoverWickBlockJointVectorCovariance, Matrix.mulVec_diagonal,
      Fintype.sum_option, Option.elim_none, Option.elim_some]
    apply congrArg₂ (· + ·)
    · ring
    · exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hPos : C.PosSemidef := posSemidef_crossoverWickBlockJointVectorCovariance B u c w
  refine tendstoInDistribution_crossoverGaussianBlockVectorSum hd F
    (measurable_crossoverWickBlockJointVectorScore B u c w) ν hLp hMean fun v ↦ ?_
  let l := innerSL ℝ v
  have hl (x : E[J]) : l x = ⟪x,v⟫ := by rw [innerSL_apply_apply, real_inner_comm]
  have hm : (∫ x, l x ∂ν) = 0 := by
    rw [l.integral_comp_id_comm IsGaussian.integrable_id]
    change l (∫ x, x ∂multivariateGaussian (0 : E[J]) C) = 0
    rw [integral_id_multivariateGaussian, map_zero]
  have hv : variance l ν = v ⬝ᵥ C *ᵥ v := by
    change variance (fun x : E[J] ↦ ⟪v,x⟫) ν = _
    rw [← covarianceBilin_self IsGaussian.memLp_two_id]
    exact covarianceBilin_multivariateGaussian hPos v v
  refine ⟨(continuous_id.inner continuous_const).measurable.aemeasurable, ?_⟩
  rw [show (fun x : E[J] ↦ ⟪x,v⟫) = (l : E[J] → ℝ) from funext fun x ↦ (hl x).symm,
    IsGaussian.map_eq_gaussianReal l, hm, hv]
  exact congrArg (fun a : ℝ ↦ gaussianReal 0 a.toNNReal) (hVar v).symm

theorem iIndepFun_crossoverWickBlockJointVectorLimit {K : Type*} {d : ℕ}
    (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (w : J → Fin d → ℝ) :
    iIndepFun (fun j (x : E[J]) ↦ x j) (multivariateGaussian 0 (crossoverWickBlockJointVectorCovariance B u c w)) := by
  let C := crossoverWickBlockJointVectorCovariance B u c w
  let μ := multivariateGaussian (0 : E[J]) C
  let P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option J ↦ ℝ)).toContinuousLinearMap
  have hP : HasGaussianLaw (fun (x : E[J]) j ↦ x j) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun P
  refine hP.iIndepFun_of_covariance_eq_zero fun i j hij ↦ ?_
  rw [covariance_eval_multivariateGaussian (posSemidef_crossoverWickBlockJointVectorCovariance B u c w)]
  exact Matrix.diagonal_apply_ne _ hij

end NHBandPoisson
