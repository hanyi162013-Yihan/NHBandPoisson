module

public import NHBandPoisson.CrossoverCenterPositiveTangentReduction

/-! In the local second trace, the diagonal edge blocks depend only
on the two Hermitian masses. The paired oriented blocks retain one
skew square. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ

private theorem trace_crossoverCenterQuadratic_conjTranspose (p P : M)
    (h : P.trace=(1/2:ℂ)*(p^2).trace) :
    Pᴴ.trace=(1/2:ℂ)*((pᴴ)^2).trace := by
  rw [Matrix.trace_conjTranspose,h,star_mul]
  have ha : star (1/2:ℂ)=1/2 := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.star_def,Complex.conj_ofReal]
  rw [mul_comm]
  change star (1/2:ℂ)*star (p^2).trace=_
  rw [ha,← Matrix.trace_conjTranspose,pow_two,Matrix.conjTranspose_mul,← pow_two]

set_option maxHeartbeats 33000000 in
theorem trace_crossoverCenterPositiveCovarianceQuadratic_hermitian_skew
    (p P x X : M) (hp : P.trace=(1/2:ℂ)*(p^2).trace)
    (hx : X.trace=(1/2:ℂ)*(x^2).trace) :
    let Q := crossoverCenterPositiveCovarianceQuadratic (-p) (p^2-P) x X
    let A := crossoverCenterHermitianPositiveLocalQuadratic (p+pᴴ) (x+xᴴ)
    Q.toBlocks₁₁.trace=A.toBlocks₁₁.trace ∧
      Q.toBlocks₂₂.trace=A.toBlocks₂₂.trace ∧
      Q.toBlocks₁₂.trace+Q.toBlocks₂₁.trace=A.toBlocks₁₂.trace+A.toBlocks₂₁.trace+
        ((p-pᴴ)^2).trace/36 := by
  intro Q A
  have hp' := trace_crossoverCenterQuadratic_conjTranspose p P hp
  have hx' := trace_crossoverCenterQuadratic_conjTranspose x X hx
  have ha : star (1/2:ℂ)=1/2 := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.star_def,Complex.conj_ofReal]
  have hb : star (1/8:ℂ)=1/8 := by
    rw [show (1/8:ℂ)=((1/8:ℝ):ℂ) by norm_num,Complex.star_def,Complex.conj_ofReal]
  simp only [pow_two] at hp hp' hx hx'
  refine ⟨?_,?_,?_⟩
  all_goals
    simp only [Q,A,crossoverCenterPositiveCovarianceQuadratic,crossoverCenterHermitianPositiveLocalQuadratic,
      Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₂₂,Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁,pow_two,Matrix.conjTranspose_add,Matrix.conjTranspose_neg,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,ha,hb,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,smul_add,neg_smul,smul_neg,sub_eq_add_neg,neg_neg,
      Matrix.trace_add,Matrix.trace_neg,Matrix.trace_smul,smul_eq_mul,hp,hp',hx,hx',
      Matrix.trace_mul_comm p pᴴ,Matrix.trace_mul_comm p x,Matrix.trace_mul_comm p xᴴ,
      Matrix.trace_mul_comm pᴴ x,Matrix.trace_mul_comm pᴴ xᴴ,Matrix.trace_mul_comm x xᴴ]
    ring

end NHBandPoisson
