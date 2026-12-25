module

public import NHBandPoisson.CrossoverConeIsotropicGaussianTangent
public import NHBandPoisson.CrossoverCompactCubicTensorMoment
public import NHBandPoisson.CrossoverSourceScalarContraction
public import NHBandPoisson.GaussianProductSquareSumBound
public import Mathlib.Probability.Independence.Integration

/-! In the isotropic Gaussian step the Gram mean is exactly its
identity value plus time times the scalar cone drift. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "J[" k "]" => Fin k × Fin k
local notation "V[" k "]" => J[k] → ℝ

private theorem memLp_crossoverConeGaussianProduct_coord (k : ℕ) (p : J[k]) :
    MemLp (fun x : V[k] ↦ x p) 2 (Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ p)

private theorem integral_crossoverConeGaussianProduct_coord (k : ℕ) (p : J[k]) :
    (∫ x : V[k], x p ∂Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)) = 0 := by
  let μ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
  have hP : MeasurePreserving (Function.eval p) μ (gaussianReal 0 1) := measurePreserving_eval _ p
  have h := integral_map hP.aemeasurable (continuous_id.aestronglyMeasurable (μ := μ.map (Function.eval p)))
  change (∫ y : ℝ, y ∂μ.map (Function.eval p)) = (∫ x : V[k], x p ∂μ) at h
  rw [hP.map_eq,integral_id_gaussianReal] at h
  exact h.symm

private theorem integral_crossoverConeGaussianProduct_coord_mul (k : ℕ) (p q : J[k]) :
    (∫ x : V[k], x p*x q ∂Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)) =
      if p=q then 1 else 0 := by
  let μ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
  by_cases hpq : p=q
  · subst q
    have hP : MeasurePreserving (Function.eval p) μ (gaussianReal 0 1) := measurePreserving_eval _ p
    have h := integral_map hP.aemeasurable ((continuous_id.pow 2).aestronglyMeasurable (μ := μ.map (Function.eval p)))
    change (∫ y : ℝ, y^2 ∂μ.map (Function.eval p)) = (∫ x : V[k], (x p)^2 ∂μ) at h
    rw [hP.map_eq] at h
    simpa only [ite_true,pow_two,NNReal.coe_one] using h.symm.trans (integral_sq_gaussianReal_zero 1)
  · have hI : iIndepFun (fun p (x : V[k]) ↦ x p) μ :=
      iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
    have h := (hI.indepFun hpq).integral_mul_eq_mul_integral
      (memLp_crossoverConeGaussianProduct_coord k p).aestronglyMeasurable
      (memLp_crossoverConeGaussianProduct_coord k q).aestronglyMeasurable
    change (∫ x : V[k], x p*x q ∂μ) = (∫ x : V[k], x p ∂μ)*(∫ x : V[k], x q ∂μ) at h
    simpa only [hpq,ite_false,μ,integral_crossoverConeGaussianProduct_coord,zero_mul] using h

private theorem integrable_and_integral_crossoverConeGaussian_entry_complex (k : ℕ) (i j : Fin k) :
    let γ := crossoverCompactHermitianGaussian k 1
    Integrable (fun H : M[k] ↦ H i j) γ ∧ (∫ H : M[k], H i j ∂γ) = 0 := by
  intro γ
  let μ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
  let F := crossoverCompactFrobeniusCoordinates k
  let B := crossoverCompactHermitianBasis k
  have hE (x : V[k]) : F x i j = ∑ p, x p • B p i j := by
    rw [show F x = ∑ p, x p • B p from crossoverCompactFrobeniusCoordinates_sum_basis x]
    simp only [Matrix.sum_apply,Matrix.smul_apply]
  have hI (p : J[k]) : Integrable (fun x : V[k] ↦ x p • B p i j) μ :=
    ((memLp_crossoverConeGaussianProduct_coord k p).integrable (by norm_num)).smul_const _
  have hF : Measurable F := F.continuous.measurable
  have he : Measurable (fun H : M[k] ↦ H i j) := measurable_id.eval_matrix
  change Integrable (fun H : M[k] ↦ H i j) (μ.map F) ∧ (∫ H : M[k], H i j ∂μ.map F) = 0
  rw [integrable_map_measure he.aestronglyMeasurable hF.aemeasurable,
    integral_map hF.aemeasurable he.aestronglyMeasurable]
  change Integrable (fun x : V[k] ↦ F x i j) μ ∧ (∫ x : V[k], F x i j ∂μ) = 0
  simp_rw [hE]
  refine ⟨integrable_finsetSum _ (fun p _ ↦ hI p),?_⟩
  rw [integral_finsetSum _ (fun p _ ↦ hI p)]
  simp only [integral_smul_const,μ,integral_crossoverConeGaussianProduct_coord,zero_smul,Finset.sum_const_zero]

set_option maxHeartbeats 2400000 in
private theorem integrable_and_integral_crossoverConeGaussian_square_entry_complex (k : ℕ) (i j : Fin k) :
    let γ := crossoverCompactHermitianGaussian k 1
    Integrable (fun H : M[k] ↦ (H*H) i j) γ ∧
      (∫ H : M[k], (H*H) i j ∂γ) = (k:ℂ)*(1:M[k]) i j := by
  intro γ
  let μ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
  let F := crossoverCompactFrobeniusCoordinates k
  let B := crossoverCompactHermitianBasis k
  have hE (x : V[k]) : (F x*F x) i j =
      ∑ p, ∑ q, (x p*x q) • (B p*B q) i j := by
    rw [show F x = ∑ p, x p • B p from crossoverCompactFrobeniusCoordinates_sum_basis x]
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_apply,
      Matrix.smul_apply,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [mul_comm (x q) (x p)]
  have hI (p q : J[k]) : Integrable (fun x : V[k] ↦ (x p*x q) • (B p*B q) i j) μ :=
    ((memLp_crossoverConeGaussianProduct_coord k p).integrable_mul
      (memLp_crossoverConeGaussianProduct_coord k q)).smul_const _
  have hF : Measurable F := F.continuous.measurable
  have he : Measurable (fun H : M[k] ↦ (H*H) i j) :=
    (continuous_id.matrix_mul continuous_id).measurable.eval_matrix
  change Integrable (fun H : M[k] ↦ (H*H) i j) (μ.map F) ∧
    (∫ H : M[k], (H*H) i j ∂μ.map F) = _
  rw [integrable_map_measure he.aestronglyMeasurable hF.aemeasurable,
    integral_map hF.aemeasurable he.aestronglyMeasurable]
  change Integrable (fun x : V[k] ↦ (F x*F x) i j) μ ∧ (∫ x : V[k], (F x*F x) i j ∂μ) = _
  simp_rw [hE]
  refine ⟨integrable_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦ hI p q)),?_⟩
  rw [integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦ hI p q))]
  simp_rw [integral_finsetSum _ (fun q _ ↦ hI _ q),integral_smul_const,μ,
    integral_crossoverConeGaussianProduct_coord_mul]
  have hS (p : J[k]) : (∑ q : J[k], (if p=q then (1:ℝ) else 0) • (B p*B q) i j) =
      (B p*B p) i j := by simp [ite_smul]
  simp_rw [hS]
  have h := congrArg (fun A : M[k] ↦ A i j) (sum_crossoverCompactHermitianBasis_sq (k := k))
  simpa only [Matrix.sum_apply,pow_two,Matrix.smul_apply,smul_eq_mul,B] using h

theorem integrable_and_integral_crossoverConeIsotropicGaussianStep_displacement_entry (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin k) :
    let γ := crossoverCompactHermitianGaussian k 1
    Integrable (fun H : M[k] ↦ (crossoverConeIsotropicGaussianStep t H-1) i j) γ ∧
      (∫ H : M[k], (crossoverConeIsotropicGaussianStep t H-1) i j ∂γ) =
        ((((k:ℝ)*t/2):ℝ):ℂ)*(1:M[k]) i j := by
  intro γ
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_crossoverCompactHermitianGaussian k
  let f (H : M[k]) := (Real.sqrt t : ℂ)*H i j
  let g (H : M[k]) := ((t/4 : ℝ) : ℂ)*(H*H) i j
  let b := ((((k:ℝ)*t/4):ℝ):ℂ)*(1:M[k]) i j
  obtain ⟨hf,hF⟩ := integrable_and_integral_crossoverConeGaussian_entry_complex k i j
  obtain ⟨hg,hG⟩ := integrable_and_integral_crossoverConeGaussian_square_entry_complex k i j
  have hE : (fun H : M[k] ↦ (crossoverConeIsotropicGaussianStep t H-1) i j) =ᵐ[γ]
      (fun H ↦ f H+g H+b) := by
    filter_upwards [ae_crossoverCompactHermitianGaussian_hermitian k] with H hH
    rw [crossoverConeIsotropicGaussianStep_eq_quadratic ht H hH]
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,f,g,b]
    ring
  have hf' : Integrable f γ := hf.const_mul _
  have hg' : Integrable g γ := hg.const_mul _
  refine ⟨((hf'.add hg').add (integrable_const b)).congr hE.symm,?_⟩
  have hfg : Integrable (fun H ↦ f H+g H) γ := hf'.add hg'
  rw [integral_congr_ae hE,integral_add hfg (integrable_const b),integral_add hf' hg',
    integral_const,probReal_univ,one_smul]
  change (∫ H : M[k], H i j ∂γ) = 0 at hF
  change (∫ H : M[k], (H*H) i j ∂γ) = _ at hG
  simp only [f,g,b,integral_const_mul,hF,hG,mul_zero,zero_add]
  push_cast
  ring

end NHBandPoisson
