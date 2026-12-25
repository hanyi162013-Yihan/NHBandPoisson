module

public import NHBandPoisson.CrossoverBorderedDeterminantGrade

/-! Reindexing the site, edge and normal coordinates preserves every
source grade. Unitary left and right factors preserve its modulus. -/

@[expose] public noncomputable section

open Matrix Polynomial

namespace NHBandPoisson

variable {I K I' K' : Type*}
  [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

theorem crossoverBorderedSourcePolynomial_submatrix
    [Fintype I'] [DecidableEq I'] [Fintype K'] [DecidableEq K']
    (D B : Matrix I I ℂ) (V : Matrix I K ℂ) (J : Matrix K I ℂ) (e : I'≃I) (f : K'≃K) :
    crossoverBorderedSourcePolynomial (D.submatrix e e) (B.submatrix e e)
        (V.submatrix e f) (J.submatrix f e)=crossoverBorderedSourcePolynomial D B V J := by
  apply Polynomial.funext
  intro z
  simp only [eval_crossoverBorderedSourcePolynomial]
  let h := e.sumCongr f
  have hM : Matrix.fromBlocks (D.submatrix e e+z • B.submatrix e e)
      (V.submatrix e f) (J.submatrix f e) (0:Matrix K' K' ℂ)=
        (Matrix.fromBlocks (D+z • B) V J (0:Matrix K K ℂ)).submatrix h h := by
    ext (i|i) (j|j) <;> rfl
  rw [hM,Matrix.det_submatrix_equiv_self]

theorem crossoverBorderedSourcePolynomial_gauge
    (L R D B : Matrix I I ℂ) (V : Matrix I K ℂ) (J : Matrix K I ℂ) :
    crossoverBorderedSourcePolynomial (L*D*R) (L*B*R) (L*V) (J*R)=
      C (L.det*R.det)*crossoverBorderedSourcePolynomial D B V J := by
  apply Polynomial.funext
  intro z
  simp only [eval_crossoverBorderedSourcePolynomial,Polynomial.eval_mul,Polynomial.eval_C]
  let L₀ := Matrix.fromBlocks L 0 0 (1:Matrix K K ℂ)
  let R₀ := Matrix.fromBlocks R 0 0 (1:Matrix K K ℂ)
  have hM : Matrix.fromBlocks (L*D*R+z • (L*B*R)) (L*V) (J*R) (0:Matrix K K ℂ)=
      L₀*Matrix.fromBlocks (D+z • B) V J (0:Matrix K K ℂ)*R₀ := by
    simp only [L₀,R₀,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
      Matrix.mul_one,Matrix.one_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_zero]
  rw [hM,Matrix.det_mul,Matrix.det_mul]
  simp only [L₀,R₀,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
  ring

theorem norm_coeff_crossoverBorderedSourcePolynomial_gauge
    (L R D B : Matrix I I ℂ) (V : Matrix I K ℂ) (J : Matrix K I ℂ) (p : ℕ)
    (hL : ‖L.det‖=1) (hR : ‖R.det‖=1) :
    ‖(crossoverBorderedSourcePolynomial (L*D*R) (L*B*R) (L*V) (J*R)).coeff p‖=
      ‖(crossoverBorderedSourcePolynomial D B V J).coeff p‖ := by
  rw [crossoverBorderedSourcePolynomial_gauge,Polynomial.coeff_C_mul,norm_mul,norm_mul,hL,hR,
    one_mul,one_mul]

end NHBandPoisson
