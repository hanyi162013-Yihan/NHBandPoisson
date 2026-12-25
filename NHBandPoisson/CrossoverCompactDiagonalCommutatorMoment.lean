module

public import NHBandPoisson.CrossoverCompactFrobeniusCoordinates
public import NHBandPoisson.GinibreSummedAngularLog
public import NHBandPoisson.GaussianProductSquareSumBound

/-! The compact commutator has an explicit second moment when one
Hermitian argument is fixed and diagonal. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" k "]" => Fin k×Fin k
local notation "V[" k "]" => J[k]→ℝ
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem integrable_and_integral_normSq_crossoverCompactGaussian_entry (k : ℕ) (v : ℝ≥0) (i j : Fin k) :
    let μ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 v)
    Integrable (fun x : V[k] ↦ ‖crossoverCompactFrobeniusCoordinates k x i j‖^2) μ ∧
      (∫ x : V[k],‖crossoverCompactFrobeniusCoordinates k x i j‖^2 ∂μ)=v := by
  intro μ
  let γ := gaussianReal 0 v
  have hI (p : J[k]) : Integrable (fun x : V[k] ↦ (x p)^2) μ :=
    ((memLp_sq_gaussianReal_zero v).comp_measurePreserving
      (measurePreserving_eval (fun _ : J[k] ↦ γ) p)).integrable (by norm_num)
  have hExp (p : J[k]) : (∫ x : V[k],(x p)^2 ∂μ)=(v:ℝ) := by
    have hP : MeasurePreserving (Function.eval p) μ γ := measurePreserving_eval (fun _ : J[k] ↦ γ) p
    have hm : Measurable (fun x : ℝ ↦ x^2) := measurable_id.pow_const _
    have h := integral_map hP.aemeasurable (hm.aestronglyMeasurable (μ:=μ.map (Function.eval p)))
    rw [hP.map_eq] at h
    exact h.symm.trans (integral_sq_gaussianReal_zero v)
  simp_rw [normSq_crossoverCompactFrobeniusCoordinates_entry]
  refine ⟨((hI (i,j)).add (hI (j,i))).div_const 2,?_⟩
  rw [integral_div,integral_add (hI (i,j)) (hI (j,i)),hExp,hExp]
  ring

theorem ginibreHilbertSchmidtSq_diagonal_commutator (k : ℕ) (a : Fin k→ℝ) (X : M[k]) :
    let D := Matrix.diagonal (fun i ↦ (a i:ℂ))
    ginibreHilbertSchmidtSq (D*X-X*D)=∑ i,∑ j,(a i-a j)^2*‖X i j‖^2 := by
  intro D
  rw [ginibreHilbertSchmidtSq_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hEntry : (D*X-X*D) i j=((a i-a j:ℝ):ℂ)*X i j := by
    unfold D
    rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    push_cast
    ring
  rw [hEntry,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

set_option maxHeartbeats 9500000 in
theorem integral_crossoverCompactGaussian_diagonal_commutator (k : ℕ) (v : ℝ≥0) (a : Fin k→ℝ) :
    let μ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 v)
    let D := Matrix.diagonal (fun i ↦ (a i:ℂ))
    let Y := crossoverCompactFrobeniusCoordinates k
    (∫ x : V[k],ginibreHilbertSchmidtSq (D*Y x-Y x*D) ∂μ)=
      2*(v:ℝ)*((k:ℝ)*(∑ i,a i^2)-(∑ i,a i)^2) := by
  intro μ D Y
  have hI (i j : Fin k) : Integrable (fun x : V[k] ↦ (a i-a j)^2*‖Y x i j‖^2) μ :=
    (integrable_and_integral_normSq_crossoverCompactGaussian_entry k v i j).1.const_mul _
  have hM (i j : Fin k) : (∫ x : V[k],‖Y x i j‖^2 ∂μ)=(v:ℝ) :=
    (integrable_and_integral_normSq_crossoverCompactGaussian_entry k v i j).2
  have hEq (x : V[k]) : ginibreHilbertSchmidtSq (D*Y x-Y x*D)=
      ∑ i,∑ j,(a i-a j)^2*‖Y x i j‖^2 := ginibreHilbertSchmidtSq_diagonal_commutator k a (Y x)
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hI _ j),integral_const_mul,hM]
  have hInner (i : Fin k) : (∑ j,(a i-a j)^2)=
      (k:ℝ)*a i^2-2*a i*(∑ j,a j)+(∑ j,a j^2) := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum]
  have hMid : (∑ i,2*a i*(∑ j,a j))=2*(∑ i,a i)^2 := by
    rw [← Finset.sum_mul,← Finset.mul_sum]
    ring
  have hS : (∑ i,∑ j,(a i-a j)^2)=2*((k:ℝ)*(∑ i,a i^2)-(∑ i,a i)^2) := by
    simp_rw [hInner]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hMid]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  simp_rw [← Finset.sum_mul]
  rw [hS]
  ring

end NHBandPoisson
