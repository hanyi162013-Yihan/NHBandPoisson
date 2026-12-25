module

public import NHBandPoisson.CrossoverCompactGaussianCommutatorMoment

/-! A two-letter quartic trace moment reduces to the entry variances
of the Frobenius Gaussian matrix. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ComplexConjugate Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" k "]" => Fin k×Fin k
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => J[k]→ℝ

theorem trace_re_diagonal_sq_mul_hermitian_sq {k : ℕ} (a : Fin k→ℝ) (Y : M[k])
    (hY : Y.IsHermitian) :
    let D := Matrix.diagonal (fun i ↦ (a i:ℂ))
    ((D^2)*(Y^2)).trace.re=∑ i,∑ j,(a i)^2*‖Y i j‖^2 := by
  intro D
  have hD : D^2=Matrix.diagonal (fun i ↦ (a i:ℂ)^2) := by
    unfold D
    simp only [pow_two,Matrix.diagonal_mul_diagonal]
  rw [hD,Matrix.trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.diagonal_mul,pow_two Y,Matrix.mul_apply,Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hEntry : conj (Y i j)=Y j i := congrFun (congrFun hY.eq j) i
  rw [← hEntry,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

set_option maxHeartbeats 8100000 in
theorem integral_crossoverCompactGaussian_trace_sq_product {k : ℕ}
    (v : ℝ≥0) (X : M[k]) (hX : X.IsHermitian) :
    (∫ Y,((X^2)*(Y^2)).trace.re ∂crossoverCompactHermitianGaussian k v)=
      (k:ℝ)*(v:ℝ)*ginibreHilbertSchmidtSq X := by
  let ν := crossoverCompactHermitianGaussian k v
  let μ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 v)
  let P := crossoverCompactFrobeniusCoordinates k
  let U : ComplexUnitary (Fin k) := hX.eigenvectorUnitary
  let D : M[k] := Matrix.diagonal (fun i ↦ (hX.eigenvalues i:ℂ))
  let C (Y : M[k]) := U.val*Y*U.valᴴ
  let F (A Y : M[k]) := ((A^2)*(Y^2)).trace.re
  have hC : Measurable C := (continuous_crossoverCompactUnitaryConjugation U).measurable
  have hF (A : M[k]) : Continuous (F A) := by
    have hW : Continuous (fun Y : M[k] ↦ (A*A)*(Y*Y)) :=
      continuous_const.matrix_mul (continuous_id.matrix_mul continuous_id)
    simp only [F,Matrix.trace,Matrix.diag_apply,pow_two]
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦ hW.matrix_elem i i)
  have hU : U.valᴴ*U.val=1 := Unitary.star_mul_self_of_mem U.property
  have hMul (A B : M[k]) : C A*C B=C (A*B) := by
    change (U.val*A*U.valᴴ)*(U.val*B*U.valᴴ)=U.val*(A*B)*U.valᴴ
    calc
      _ = U.val*A*(U.valᴴ*U.val)*B*U.valᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one,Matrix.mul_assoc U.val A B]
  have hTrace (A : M[k]) : (C A).trace=A.trace := by
    change (U.val*A*U.valᴴ).trace=A.trace
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul]
  have hSpec : X=C D := hX.spectral_theorem
  have hRotate : ν.map C=ν := map_crossoverCompactHermitianGaussian_unitary v U
  change (∫ Y,F X Y ∂ν)=_
  have h := integral_map (μ:=ν) hC.aemeasurable (hF X).aestronglyMeasurable
  rw [hRotate] at h
  rw [h]
  have hPoint (Y : M[k]) : F X (C Y)=F D Y := by
    rw [hSpec]
    unfold F
    simp only [pow_two,hMul,hTrace]
  simp_rw [hPoint]
  have hP := P.continuous.measurable
  change (∫ Y,F D Y ∂μ.map P)=_
  rw [integral_map hP.aemeasurable (hF D).aestronglyMeasurable]
  have hD (x : V[k]) : F D (P x)=∑ i,∑ j,(hX.eigenvalues i)^2*‖P x i j‖^2 :=
    trace_re_diagonal_sq_mul_hermitian_sq hX.eigenvalues (P x)
      (isHermitian_crossoverCompactFrobeniusCoordinates x)
  have hI (i j : Fin k) : Integrable (fun x : V[k] ↦ (hX.eigenvalues i)^2*‖P x i j‖^2) μ :=
    (integrable_and_integral_normSq_crossoverCompactGaussian_entry k v i j).1.const_mul _
  have hMean (i j : Fin k) : (∫ x : V[k],‖P x i j‖^2 ∂μ)=(v:ℝ) :=
    (integrable_and_integral_normSq_crossoverCompactGaussian_entry k v i j).2
  simp_rw [hD]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hI _ j),integral_const_mul,hMean]
  rw [ginibreHilbertSchmidtSq_hermitian_eigenvalues X hX]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [mul_left_comm (k:ℝ)]
  rw [← Finset.sum_mul]
  ring

end NHBandPoisson
