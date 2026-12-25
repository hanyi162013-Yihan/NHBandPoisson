module

public import NHBandPoisson.RankOneDetRadialMean

/-! Contracting a single affine rank-one direction gives a fourth
determinant moment of degree at most four. -/

@[expose] public section

open Set MeasureTheory Polynomial
open scoped Matrix Polynomial ComplexConjugate

namespace NHBandPoisson

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

theorem exists_rankOneAffineDet_fourthPolynomial (A : Matrix I I ℂ) (u v : I → ℂ) :
    ∃ p : ℂ[X], p.natDegree≤4 ∧ ∀ s : ℝ,
      p.eval (s:ℂ)=((‖(A+(s:ℂ) • Matrix.vecMulVec u v).det‖^4 : ℝ):ℂ) := by
  let b := (A+Matrix.vecMulVec u v).det-A.det
  let P := radialDetAffinePolynomial A.det b
  let Q := radialDetConjPolynomial P
  have hP : P.natDegree≤1 := radialDetAffinePolynomial_natDegree_le _ _
  have hQ : Q.natDegree≤1 := natDegree_map_le.trans hP
  have hPQ : (P*Q).natDegree≤2 := natDegree_mul_le.trans (add_le_add hP hQ)
  refine ⟨(P*Q)^2,natDegree_pow_le_of_le 2 hPQ,fun s ↦ ?_⟩
  have he : P.eval (s:ℂ)=(A+(s:ℂ) • Matrix.vecMulVec u v).det := by
    rw [det_add_smul_vecMulVec_affine]
    simp [P,b,radialDetAffinePolynomial]
  rw [eval_pow,eval_mul,show Q.eval (s:ℂ)=conj (P.eval (s:ℂ)) from radialDetConjPolynomial_eval _ _,
    he,Complex.mul_conj,← Complex.sq_norm,← Complex.ofReal_pow]
  congr 1
  ring

theorem exists_rankOneAffineDet_meanFourthPolynomial (μ : Measure Ω) (A : Ω → Matrix I I ℂ)
    (u v : I → ℂ) (hInt : ∀ s : ℝ, Integrable (fun ω ↦ ‖(A ω+(s:ℂ) • Matrix.vecMulVec u v).det‖^4) μ) :
    ∃ c : Fin 13 → ℂ, ∀ s∈Icc (0:ℝ) 1,
      vectorPolynomialEval c (s:ℂ)=
        (((∫ ω, ‖(A ω+(s:ℂ) • Matrix.vecMulVec u v).det‖^4 ∂μ):ℝ):ℂ) := by
  let f (ω : Ω) (s : ℝ) : ℂ := ((‖(A ω+(s:ℂ) • Matrix.vecMulVec u v).det‖^4 : ℝ):ℂ)
  obtain ⟨p,hD,hp⟩ := exists_polynomial_integral_realInterval μ 12 f
    (fun s _ ↦ Complex.ofRealCLM.integrable_comp (hInt s)) (fun ω ↦ by
      obtain ⟨p,hD,hp⟩ := exists_rankOneAffineDet_fourthPolynomial (A ω) u v
      exact ⟨p,hD.trans (by decide),fun s _ ↦ hp s⟩)
  refine ⟨fun i ↦ p.coeff i.val,fun s hs ↦ ?_⟩
  rw [vectorPolynomialEval_coeff hD,hp s hs]
  exact integral_complex_ofReal

end NHBandPoisson
