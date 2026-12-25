module

public import NHBandPoisson.CrossoverCompactHermitianJordan
public import NHBandPoisson.CrossoverCompactGaussianFourthTrace
public import NHBandPoisson.CrossoverGaussianBilinearMoment

/-! The squared Frobenius norm of the symmetric compact cubic trace
tensor has an explicit formula at every rank. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace NHBandPoisson

local notation "J[" k "]" => Fin k×Fin k
local notation "V[" k "]" => J[k]→ℝ
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem crossoverCompactFrobeniusCoordinates_sum_basis {k : ℕ} (x : V[k]) :
    crossoverCompactFrobeniusCoordinates k x=∑ p,x p • crossoverCompactHermitianBasis k p := by
  have h := congrArg (crossoverCompactFrobeniusCoordinates k) (pi_eq_sum_univ' x)
  simpa only [map_sum,map_smul,crossoverCompactHermitianBasis] using h

theorem trace_re_crossoverCompactFrobeniusCoordinates_triple {k : ℕ} (x y : V[k]) (Z : M[k]) :
    ((crossoverCompactFrobeniusCoordinates k x)*(crossoverCompactFrobeniusCoordinates k y)*Z).trace.re=
      ∑ j,(∑ i,
        ((crossoverCompactHermitianBasis k i)*(crossoverCompactHermitianBasis k j)*Z).trace.re*x i)*y j := by
  rw [crossoverCompactFrobeniusCoordinates_sum_basis x,crossoverCompactFrobeniusCoordinates_sum_basis y]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

set_option maxHeartbeats 7400000 in
theorem sum_sq_crossoverCompactHermitianBasis_cubicTrace (k : ℕ) :
    let H := crossoverCompactHermitianBasis k
    (∑ p,∑ j,∑ i,((H i*H j*H p).trace.re)^2)=((k:ℝ)^3+k)/2 := by
  intro H
  let P := crossoverCompactFrobeniusCoordinates k
  let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
  let ν := γ.prod γ
  let f (p : J[k]) (x : V[k]×V[k]) := ((P x.1*P x.2*H p).trace.re)^2
  let G (x : V[k]×V[k]) := ginibreHilbertSchmidtSq (crossoverCompactHermitianJordan (P x.1) (P x.2))
  have hMom (p : J[k]) : Integrable (f p) ν ∧
      (∫ x,f p x ∂ν)=∑ j,∑ i,((H i*H j*H p).trace.re)^2 := by
    have h := integrable_and_integral_sq_gaussianProduct_bilinear
      (fun i j : J[k] ↦ (H i*H j*H p).trace.re)
    have hEq (x : V[k]×V[k]) : f p x =
        (∑ j,(∑ i,(H i*H j*H p).trace.re*x.1 i)*x.2 j)^2 :=
      congrArg (fun a : ℝ ↦ a^2)
        (trace_re_crossoverCompactFrobeniusCoordinates_triple x.1 x.2 (H p))
    rw [funext hEq]
    exact h
  have hSum (x : V[k]×V[k]) : ∑ p,f p x=G x :=
    sum_sq_trace_re_crossoverCompactHermitianBasis_triple (P x.1) (P x.2)
      (isHermitian_crossoverCompactFrobeniusCoordinates x.1)
      (isHermitian_crossoverCompactFrobeniusCoordinates x.2)
  have hM := integrable_and_integral_crossoverCompactGaussianTraceMixedSquare k
  have hA := integrable_and_integral_crossoverCompactGaussianTraceAlternating k
  have hG (x : V[k]×V[k]) : G x=
      (1/2:ℝ)*((P x.1^2*P x.2^2).trace.re+((P x.1*P x.2)^2).trace.re) :=
    ginibreHilbertSchmidtSq_crossoverCompactHermitianJordan (P x.1) (P x.2)
      (isHermitian_crossoverCompactFrobeniusCoordinates x.1)
      (isHermitian_crossoverCompactFrobeniusCoordinates x.2)
  calc
    _ = ∑ p,∫ x,f p x ∂ν := by simp only [(hMom _).2]
    _ = ∫ x,(∑ p,f p x) ∂ν := (integral_finsetSum _ fun p _ ↦ (hMom p).1).symm
    _ = ∫ x,G x ∂ν := integral_congr_ae (ae_of_all _ hSum)
    _ = _ := by
      simp_rw [hG]
      erw [integral_const_mul,integral_add hM.1 hA.1,hM.2,hA.2]
      ring

end NHBandPoisson
