module

public import NHBandPoisson.CrossoverCompactGaussianConjugation
public import NHBandPoisson.CrossoverCompactDiagonalCommutatorMoment
public import NHBandPoisson.CrossoverCompactHeatTrace

/-! The diagonal calculation extends to a fixed Hermitian argument
by unitary invariance of the Frobenius Gaussian law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" k "]" => Fin k×Fin k
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => J[k]→ℝ

theorem continuous_ginibreHilbertSchmidtSq_crossoverCommutator {k : ℕ} (X : M[k]) :
    Continuous (fun Y : M[k] ↦ ginibreHilbertSchmidtSq (X*Y-Y*X)) := by
  have h := (continuous_const.matrix_mul continuous_id : Continuous (fun Y : M[k] ↦ X*Y)).sub
    (continuous_id.matrix_mul continuous_const : Continuous (fun Y : M[k] ↦ Y*X))
  simp_rw [ginibreHilbertSchmidtSq_eq_sum]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (h.matrix_elem i j).norm.pow 2

theorem ginibreHilbertSchmidtSq_unitary_conjugated_commutator {k : ℕ}
    (U : ComplexUnitary (Fin k)) (A B : M[k]) :
    let C (X : M[k]) := U.val*X*U.valᴴ
    ginibreHilbertSchmidtSq (C A*C B-C B*C A)=ginibreHilbertSchmidtSq (A*B-B*A) := by
  intro C
  have hU : U.valᴴ*U.val=1 := Unitary.star_mul_self_of_mem U.property
  have hMul (X Y : M[k]) : C X*C Y=C (X*Y) := by
    change (U.val*X*U.valᴴ)*(U.val*Y*U.valᴴ)=U.val*(X*Y)*U.valᴴ
    calc
      _ = U.val*X*(U.valᴴ*U.val)*Y*U.valᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one,Matrix.mul_assoc U.val X Y]
  rw [hMul,hMul]
  change ginibreHilbertSchmidtSq ((U.val*(A*B))*U.valᴴ-(U.val*(B*A))*U.valᴴ)=_
  rw [← Matrix.sub_mul,← Matrix.mul_sub,ginibreHilbertSchmidtSq_unitary_conjugation]

set_option maxHeartbeats 9100000 in
theorem integral_crossoverCompactGaussian_hermitian_commutator {k : ℕ}
    (v : ℝ≥0) (X : M[k]) (hX : X.IsHermitian) :
    (∫ Y,ginibreHilbertSchmidtSq (X*Y-Y*X) ∂crossoverCompactHermitianGaussian k v)=
      2*(v:ℝ)*((k:ℝ)*ginibreHilbertSchmidtSq X-(X.trace.re)^2) := by
  let ν := crossoverCompactHermitianGaussian k v
  let μ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 v)
  let U : ComplexUnitary (Fin k) := hX.eigenvectorUnitary
  let D : M[k] := Matrix.diagonal (fun i ↦ (hX.eigenvalues i:ℂ))
  let C (Y : M[k]) := U.val*Y*U.valᴴ
  let F (A Y : M[k]) := ginibreHilbertSchmidtSq (A*Y-Y*A)
  have hC : Measurable C := (continuous_crossoverCompactUnitaryConjugation U).measurable
  have hF (A : M[k]) : Continuous (F A) := continuous_ginibreHilbertSchmidtSq_crossoverCommutator A
  have hRotate : ν.map C=ν := map_crossoverCompactHermitianGaussian_unitary v U
  have hSpec : X=C D := hX.spectral_theorem
  change (∫ Y,F X Y ∂ν)=_
  have h := integral_map (μ:=ν) hC.aemeasurable (hF X).aestronglyMeasurable
  rw [hRotate] at h
  rw [h]
  have hP (Y : M[k]) : F X (C Y)=F D Y := by
    rw [hSpec]
    exact ginibreHilbertSchmidtSq_unitary_conjugated_commutator U D Y
  simp_rw [hP]
  have hMeas := (crossoverCompactFrobeniusCoordinates k).continuous.measurable
  change (∫ Y,F D Y ∂μ.map (crossoverCompactFrobeniusCoordinates k))=_
  rw [integral_map hMeas.aemeasurable (hF D).aestronglyMeasurable]
  have hTail := integral_crossoverCompactGaussian_diagonal_commutator k v hX.eigenvalues
  change (∫ x : V[k],F D (crossoverCompactFrobeniusCoordinates k x) ∂μ)=_ at hTail
  rw [hTail,ginibreHilbertSchmidtSq_hermitian_eigenvalues X hX,hX.trace_eq_sum_eigenvalues,Complex.re_sum]
  rfl

end NHBandPoisson
