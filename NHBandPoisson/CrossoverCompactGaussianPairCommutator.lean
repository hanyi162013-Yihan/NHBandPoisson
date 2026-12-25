module

public import NHBandPoisson.CrossoverCompactGaussianCommutatorMoment
public import NHBandPoisson.CrossoverCompactCommutatorQuartic
public import NHBandPoisson.CrossoverCompactHeatQuadraticGaussian

/-! The Brownian tangent commutator has its explicit rank polynomial
under the independent Gaussian pair and under the filtered adjacent
Gaussian pair used by the compact heat bridge. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" k "]" => Fin k×Fin k
local notation "V[" k "]" => J[k]→ℝ
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 9400000 in
private theorem integrable_and_integral_crossoverCompactStandardizedCommutator_independent (k : ℕ) :
    let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
    Integrable (@crossoverCompactStandardizedCommutator k) (γ.prod γ) ∧
    (∫ x : V[k]×V[k],crossoverCompactStandardizedCommutator x ∂γ.prod γ)=
      2*(k:ℝ)*((k:ℝ)^2-1) := by
  intro γ
  let P := crossoverCompactFrobeniusCoordinates k
  let F := @crossoverCompactStandardizedCommutator k
  let S (x : V[k]) := ∑ p,(x p)^2
  let K := (k:ℝ)^2
  have hS₀ (x : V[k]) : 0≤S x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hNorm (x : V[k]) : ‖x‖^2≤S x := by
    have h : ‖x‖≤Real.sqrt (S x) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (S x))).mpr fun p ↦ by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg (S x))).mp
      rw [Real.sq_sqrt (hS₀ x),Real.norm_eq_abs,sq_abs]
      exact Finset.single_le_sum (fun q (_ : q∈Finset.univ) ↦ sq_nonneg (x q)) (Finset.mem_univ p)
    exact (Real.sq_sqrt (hS₀ x)) ▸ pow_le_pow_left₀ (norm_nonneg _) h 2
  have hS : Integrable S γ := by
    apply integrable_finsetSum
    intro p _
    exact ((memLp_sq_gaussianReal_zero 1).comp_measurePreserving
      (measurePreserving_eval (fun _ : J[k] ↦ gaussianReal 0 1) p)).integrable (by norm_num)
  have hSq (x : V[k]) : ‖P x‖^2≤K^2*S x := by
    have hx : ‖P x‖≤K*‖x‖ := norm_crossoverCompactFrobeniusCoordinates_le x
    have h := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hNorm x) (sq_nonneg _))
  have hBound (x : V[k]×V[k]) : ‖F x‖≤(4*K^5)*(S x.1*S x.2) := by
    let A := P x.1
    let B := P x.2
    have hM : ‖A*B-B*A‖≤2*‖A‖*‖B‖ := by
      calc
        _ ≤ ‖A*B‖+‖B*A‖ := norm_sub_le _ _
        _ ≤ ‖A‖*‖B‖+‖B‖*‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = _ := by ring
    have h₀ : 0≤F x := ginibreHilbertSchmidtSq_nonneg' _
    rw [Real.norm_of_nonneg h₀]
    change ginibreHilbertSchmidtSq (A*B-B*A)≤_
    calc
      _ ≤ K*‖A*B-B*A‖^2 := ginibreHilbertSchmidtSq_le_operator _
      _ ≤ K*(2*‖A‖*‖B‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM 2) (sq_nonneg _)
      _ = (4*K)*(‖A‖^2*‖B‖^2) := by ring
      _ ≤ (4*K)*(K^2*S x.1*(K^2*S x.2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hSq x.1) (hSq x.2) (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (hS₀ x.1))) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by ring
  have hI : Integrable F (γ.prod γ) := ((hS.mul_prod hS).const_mul (4*K^5)).mono'
    continuous_crossoverCompactStandardizedCommutator.aestronglyMeasurable (ae_of_all _ hBound)
  refine ⟨hI,?_⟩
  change (∫ x,F x ∂γ.prod γ)=_
  rw [integral_prod F hI]
  have hInner (x : V[k]) : (∫ y,F (x,y) ∂γ)=48*crossoverCompactStandardHeatQuadratic k x := by
    have hx := integral_crossoverCompactGaussian_hermitian_commutator 1 (P x)
      (isHermitian_crossoverCompactFrobeniusCoordinates x)
    change (∫ Y,ginibreHilbertSchmidtSq (P x*Y-Y*P x) ∂γ.map P)=_ at hx
    rw [integral_map P.continuous.measurable.aemeasurable
      (continuous_ginibreHilbertSchmidtSq_crossoverCommutator (P x)).aestronglyMeasurable] at hx
    change (∫ y,ginibreHilbertSchmidtSq (P x*P y-P y*P x) ∂γ)=_
    rw [hx,ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates,
      trace_re_crossoverCompactFrobeniusCoordinates,NNReal.coe_one,crossoverCompactStandardHeatQuadratic]
    ring
  simp_rw [hInner]
  rw [integral_const_mul,(memLp_and_integral_crossoverCompactStandardHeatQuadratic_gaussian k).2,
    crossoverCompactHeatTimeCoefficient]
  ring

theorem integrable_crossoverCompactStandardizedCommutator_independent (k : ℕ) :
    let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
    Integrable (@crossoverCompactStandardizedCommutator k) (γ.prod γ) :=
  (integrable_and_integral_crossoverCompactStandardizedCommutator_independent k).1

theorem integral_crossoverCompactStandardizedCommutator_independent (k : ℕ) :
    let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
    (∫ x : V[k]×V[k],crossoverCompactStandardizedCommutator x ∂γ.prod γ)=
      2*(k:ℝ)*((k:ℝ)^2-1) :=
  (integrable_and_integral_crossoverCompactStandardizedCommutator_independent k).2

theorem crossoverCompactStandardizedCommutator_adjacent (k : ℕ) (r a d : ℝ) (x : V[k]×V[k]) :
    crossoverCompactStandardizedCommutator (r • x.2,a • x.1+d • x.2)=
      (r*a)^2*crossoverCompactStandardizedCommutator x := by
  let P := crossoverCompactFrobeniusCoordinates k
  let X := P x.1
  let Y := P x.2
  unfold crossoverCompactStandardizedCommutator
  change ginibreHilbertSchmidtSq (P (r • x.2)*P (a • x.1+d • x.2)-
    P (a • x.1+d • x.2)*P (r • x.2))=(r*a)^2*ginibreHilbertSchmidtSq (X*Y-Y*X)
  rw [map_smul,map_add,map_smul,map_smul]
  change ginibreHilbertSchmidtSq ((r • Y)*(a • X+d • Y)-(a • X+d • Y)*(r • Y))=_
  have h : (r • Y)*(a • X+d • Y)-(a • X+d • Y)*(r • Y)=(r • Y)*(a • X)-(a • X)*(r • Y) := by
    rw [Matrix.mul_add,Matrix.add_mul]
    have hYY : (r • Y)*(d • Y)=(d • Y)*(r • Y) := by
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm d r]
    rw [hYY,add_sub_add_right_eq_sub]
  rw [h,ginibreHilbertSchmidtSq_commutator_real_smul,← neg_sub,
    ginibreHilbertSchmidtSq_eq_sum,ginibreHilbertSchmidtSq_eq_sum]
  simp only [Matrix.neg_apply,norm_neg]

theorem integral_crossoverCompactStandardizedCommutator_adjacent (k : ℕ) (r a d : ℝ) :
    let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
    (∫ x : V[k]×V[k],crossoverCompactStandardizedCommutator (r • x.2,a • x.1+d • x.2) ∂γ.prod γ)=
      (r*a)^2*(2*(k:ℝ)*((k:ℝ)^2-1)) := by
  intro γ
  simp_rw [crossoverCompactStandardizedCommutator_adjacent k r a d]
  rw [integral_const_mul,integral_crossoverCompactStandardizedCommutator_independent k]

end NHBandPoisson
