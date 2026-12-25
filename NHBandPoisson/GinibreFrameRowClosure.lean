module

public import NHBandPoisson.SchurFlagFrameIncrements
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Algebra.BigOperators.Fin

/-! Multiplying the Cholesky increments produces a linear weighted closure equation in each last row. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k
local notation "M" => Matrix I I ℂ
local notation "U" => Mˣ
local notation "V" => (I → ℂ)
local notation "J" => I ⊕ Fin 1

def ginibreFrameRow (B : U) (d : ℝ) (η : V) : Matrix J J ℂ :=
  Matrix.fromBlocks B.val 0 (Matrix.replicateRow (Fin 1) (η ᵥ* B.val))
    ((Real.exp d:ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))

theorem ginibreFrameRow_one : ginibreFrameRow (1:U) 0 (0:V)=1 := by
  simp [ginibreFrameRow,Matrix.fromBlocks_one]

theorem ginibreFrameRow_mul (B B' : U) (d d' : ℝ) (η η' : V) :
    ginibreFrameRow B d η * ginibreFrameRow B' d' η' =
      ginibreFrameRow (B*B') (d+d') (η+(Real.exp d:ℂ) • (η' ᵥ* (B⁻¹:U).val)) := by
  have hCancel : (B⁻¹:U).val*(B.val*B'.val)=B'.val := by
    rw [← Matrix.mul_assoc]
    simp
  have hLine : (η+(Real.exp d:ℂ) • (η' ᵥ* (B⁻¹:U).val)) ᵥ* (B*B').val =
      (η ᵥ* B.val) ᵥ* B'.val + (Real.exp d:ℂ) • (η' ᵥ* B'.val) := by
    change (η+(Real.exp d:ℂ) • (η' ᵥ* (B⁻¹:U).val)) ᵥ* (B.val*B'.val)=_
    rw [add_vecMul,smul_vecMul,vecMul_vecMul,vecMul_vecMul,hCancel]
  have hRep (v : V) (A : M) :
      Matrix.replicateRow (Fin 1) v * A = Matrix.replicateRow (Fin 1) (v ᵥ* A) := by
    ext i j
    rfl
  have hAdd (v w : V) : Matrix.replicateRow (Fin 1) (v+w) =
      Matrix.replicateRow (Fin 1) v + Matrix.replicateRow (Fin 1) w := rfl
  unfold ginibreFrameRow
  rw [Matrix.fromBlocks_multiply,hLine]
  simp [hRep,hAdd,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.exp_add,
    Complex.ofReal_mul,Matrix.replicateRow_smul,mul_comm]

theorem ginibreFrameRow_eq_one_iff (B : U) (d : ℝ) (η : V) :
    ginibreFrameRow B d η=1 ↔ B=1 ∧ d=0 ∧ η=0 := by
  constructor
  · intro h
    rw [← Matrix.fromBlocks_one] at h
    have hB : B=1 := Units.ext (congrArg Matrix.toBlocks₁₁ h)
    subst B
    have hd : Real.exp d=1 := by
      have he := congrArg (fun A : Matrix J J ℂ ↦ (A (.inr 0) (.inr 0)).re) h
      simpa only [ginibreFrameRow,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,Matrix.one_apply_eq,
        smul_eq_mul,mul_one,Complex.ofReal_re,Complex.one_re] using he
    have hη : η=0 := by
      funext i
      have he := congrArg (fun A : Matrix J J ℂ ↦ A (.inr 0) (.inl i)) h
      simpa [ginibreFrameRow] using he
    exact ⟨rfl,Real.exp_injective (hd.trans Real.exp_zero.symm),hη⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ginibreFrameRow_one

end NHBandPoisson
