module

public import NHBandPoisson.CrossoverCenterPhysicalPositiveJets

/-! The local positive second trace in Hermitian mass coordinates
uses only the two squared masses and their trace pairing. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "B" => Matrix (F⊕F) (F⊕F) ℂ

def crossoverCenterHermitianPositiveLocalQuadratic (p x : M) : B :=
  crossoverCenterPositiveCovarianceQuadratic ((-(1/2):ℂ) • p) ((1/8:ℂ) • p^2)
    ((1/2:ℂ) • x) ((1/8:ℂ) • x^2)

set_option maxHeartbeats 17500000 in
theorem trace_crossoverCenterHermitianPositiveLocalQuadratic (p x : M)
    (hp : p.IsHermitian) (hx : x.IsHermitian) :
    let Q := crossoverCenterHermitianPositiveLocalQuadratic p x
    let P := (p^2).trace
    let S := (p*x).trace
    let X := (x^2).trace
    Q.toBlocks₁₁.trace= -P/81-S/81+X/162 ∧
      Q.toBlocks₁₂.trace= -7*P/648-2*S/81+X/81 ∧
      Q.toBlocks₂₁.trace= -7*P/648-2*S/81+X/81 ∧
      Q.toBlocks₂₂.trace= P/162-4*S/81+2*X/81 := by
  intro Q P S X
  have h₂ : star (1/2:ℂ)=1/2 := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.star_def,Complex.conj_ofReal]
  have h₈ : star (1/8:ℂ)=1/8 := by
    rw [show (1/8:ℂ)=((1/8:ℝ):ℂ) by norm_num,Complex.star_def,Complex.conj_ofReal]
  simp only [Q,P,S,X,crossoverCenterHermitianPositiveLocalQuadratic,crossoverCenterPositiveCovarianceQuadratic,
    Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,
    Matrix.conjTranspose_neg,Matrix.conjTranspose_smul,h₂,h₈,pow_two,
    Matrix.conjTranspose_mul,hp.eq,hx.eq,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,
    Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_add,smul_sub,smul_neg,neg_smul,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_neg,Matrix.trace_smul,smul_eq_mul,
    Matrix.trace_mul_comm x p]
  exact ⟨by ring,by ring,by ring,by ring⟩

end NHBandPoisson
