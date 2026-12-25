module

public import NHBandPoisson.CrossoverBorderedDeterminantGrade
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A factorial majorant for the integrated grades gives an
exponential majorant for the determinant itself. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory

namespace NHBandPoisson

private theorem crossoverBorderedSourcePolynomial_eq_det {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (D B : Matrix I I ℂ) (V : Matrix I K ℂ) (J : Matrix K I ℂ) :
    crossoverBorderedSourcePolynomial D B V J =
      ((Matrix.fromBlocks D V J (0:Matrix K K ℂ)).map C+
        (X:ℂ[X]) • (Matrix.fromBlocks B 0 0 (0:Matrix K K ℂ)).map C).det := by
  unfold crossoverBorderedSourcePolynomial
  congr 1
  ext (i|i) (j|j) <;> simp [Matrix.smul_apply]

theorem natDegree_crossoverBorderedSourcePolynomial_le {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (D B : Matrix I I ℂ) (V : Matrix I K ℂ) (J : Matrix K I ℂ) :
    (crossoverBorderedSourcePolynomial D B V J).natDegree≤Fintype.card I+Fintype.card K := by
  let A := Matrix.fromBlocks B 0 0 (0:Matrix K K ℂ)
  let C₀ := Matrix.fromBlocks D V J (0:Matrix K K ℂ)
  rw [crossoverBorderedSourcePolynomial_eq_det,add_comm,← Fintype.card_sum]
  exact Polynomial.natDegree_det_X_add_C_le A C₀

theorem continuous_coeff_crossoverBorderedSourcePolynomial {I K Ω : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [TopologicalSpace Ω]
    {D B : Ω→Matrix I I ℂ} {V : Ω→Matrix I K ℂ} {J : Ω→Matrix K I ℂ}
    (hD : Continuous D) (hB : Continuous B) (hV : Continuous V) (hJ : Continuous J) (p : ℕ) :
    Continuous (fun x ↦ (crossoverBorderedSourcePolynomial (D x) (B x) (V x) (J x)).coeff p) := by
  simp only [crossoverBorderedSourcePolynomial_eq_det]
  exact (continuous_coeff_det_add_X_smul_pair p).comp
    ((hD.matrix_fromBlocks hV hJ continuous_const).prodMk
      (hB.matrix_fromBlocks continuous_const continuous_const continuous_const))

theorem norm_polynomial_eval_one_le_exp (P : ℂ[X]) {d : ℕ} (hD : P.natDegree≤d)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hC : ∀ j≤d, ‖P.coeff j‖≤A*(B^j/(j.factorial:ℝ))) :
    ‖P.eval 1‖≤A*Real.exp B := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  simp only [one_pow,mul_one]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (d+1), A*(B^j/(j.factorial:ℝ)) :=
      Finset.sum_le_sum (fun j hj ↦ hC j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    _ ≤ A*∑' j : ℕ,B^j/(j.factorial:ℝ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Real.summable_pow_div_factorial B).sum_le_tsum _ (fun j _ ↦ by positivity)) hA
    _ = _ := by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

theorem integral_norm_polynomial_eval_one_le_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (P : Ω→ℂ[X]) (d : ℕ) (hD : ∀ x,(P x).natDegree≤d)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hI : ∀ j≤d, Integrable (fun x ↦ (P x).coeff j) μ)
    (hC : ∀ j≤d, (∫ x,‖(P x).coeff j‖ ∂μ)≤A*(B^j/(j.factorial:ℝ))) :
    Integrable (fun x ↦ (P x).eval 1) μ ∧ (∫ x,‖(P x).eval 1‖ ∂μ)≤A*Real.exp B := by
  let S := Finset.range (d+1)
  have hEval (x : Ω) : (P x).eval 1=∑ j ∈ S,(P x).coeff j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hD x))]
    simp only [S,one_pow,mul_one]
  have hJ (j : ℕ) (hj : j∈S) : Integrable (fun x ↦ (P x).coeff j) μ :=
    hI j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hNorm : Integrable (fun x ↦ ∑ j∈S,‖(P x).coeff j‖) μ :=
    integrable_finsetSum S (fun j hj ↦ (hJ j hj).norm)
  have hEvalI : Integrable (fun x ↦ (P x).eval 1) μ :=
    (integrable_finsetSum S hJ).congr (ae_of_all _ fun x ↦ (hEval x).symm)
  refine ⟨hEvalI,?_⟩
  calc
    _ ≤ ∫ x,∑ j∈S,‖(P x).coeff j‖ ∂μ := integral_mono hEvalI.norm hNorm fun x ↦ by
      rw [hEval]
      exact norm_sum_le _ _
    _ = ∑ j ∈ S,∫ x,‖(P x).coeff j‖ ∂μ := integral_finsetSum S (fun j hj ↦ (hJ j hj).norm)
    _ ≤ ∑ j ∈ S,A*(B^j/(j.factorial:ℝ)) := Finset.sum_le_sum fun j hj ↦
      hC j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ ≤ A*∑' j : ℕ,B^j/(j.factorial:ℝ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Real.summable_pow_div_factorial B).sum_le_tsum S (fun j _ ↦ by positivity)) hA
    _ = _ := by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

end NHBandPoisson
