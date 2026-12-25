module

public import NHBandPoisson.OpenBondProfile
public import NHBandPoisson.UnitaryDirection

/-! Block conjugation restricted to an interval and its action on a
scalar projection of the interval resolvent. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate BigOperators

namespace NHBandPoisson

variable {W n r : ℕ}

def blockConjugation (U : Fin n → Matrix (Fin W) (Fin W) ℂ) (A : BandMatrix W n) : BandMatrix W n :=
  diagonalBlockMatrix U*A*(diagonalBlockMatrix U)ᴴ

theorem measurable_blockConjugation (U : Fin n → Matrix (Fin W) (Fin W) ℂ) :
    Measurable (blockConjugation U) :=
  ((continuous_const.mul continuous_id).mul continuous_const).measurable

theorem extractBlock_blockConjugation (U : Fin n → Matrix (Fin W) (Fin W) ℂ)
    (A : BandMatrix W n) (b c : Fin n) :
    extractBlock (blockConjugation U A) b c=U b*extractBlock A b c*(U c)ᴴ := by
  rw [blockConjugation,diagonalBlockMatrix_conjTranspose,extractBlock_mul_diagonalBlockMatrix,
    extractBlock_diagonalBlockMatrix_mul]

theorem blockConjugation_submatrix_interval (s : ℕ) (hr : s+r≤n)
    (U : Fin n → Matrix (Fin W) (Fin W) ℂ) (A : BandMatrix W n) :
    (blockConjugation U A).submatrix (boxIntervalSiteEmbedding W s hr) (boxIntervalSiteEmbedding W s hr) =
      blockConjugation (fun b ↦ U (boxIntervalBlockEmbedding s hr b))
        (A.submatrix (boxIntervalSiteEmbedding W s hr) (boxIntervalSiteEmbedding W s hr)) := by
  let e := boxIntervalSiteEmbedding W s hr
  let d := boxIntervalBlockEmbedding s hr
  ext i j
  have h : extractBlock ((blockConjugation U A).submatrix e e) i.1 j.1 =
      extractBlock (blockConjugation (fun b ↦ U (d b)) (A.submatrix e e)) i.1 j.1 := by
    change extractBlock (blockConjugation U A) (d i.1) (d j.1)=_
    rw [extractBlock_blockConjugation,extractBlock_blockConjugation]
    rfl
  exact congrArg (fun M : Matrix (Fin W) (Fin W) ℂ ↦ M i.2 j.2) h

theorem shiftedBandMatrix_blockConjugation (U : Fin n → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, U b*(U b)ᴴ=1) (z : ℂ) (A : BandMatrix W n) :
    shiftedBandMatrix (blockConjugation U A) z=blockConjugation U (shiftedBandMatrix A z) := by
  unfold shiftedBandMatrix blockConjugation
  rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    diagonalBlockMatrix_mul_conjTranspose U hU]

theorem inv_blockConjugation (U : Fin n → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, U b*(U b)ᴴ=1) (M : BandMatrix W n) (hM : M.det≠0) :
    (blockConjugation U M)⁻¹=blockConjugation U M⁻¹ := by
  apply Matrix.inv_eq_right_inv
  let D := diagonalBlockMatrix U
  have hD : D*Dᴴ=1 := diagonalBlockMatrix_mul_conjTranspose U hU
  have hD' : Dᴴ*D=1 := mul_eq_one_comm.mp hD
  change (D*M*Dᴴ)*(D*M⁻¹*Dᴴ)=1
  calc
    _ = D*M*(Dᴴ*D)*M⁻¹*Dᴴ := by noncomm_ring
    _ = 1 := by
      rw [hD',mul_one,Matrix.mul_assoc D M M⁻¹,Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM),
        mul_one,hD]

theorem intervalResolvent_blockConjugation (s : ℕ) (hr : s+r≤n)
    (U : Fin n → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b*(U b)ᴴ=1)
    (z : ℂ) (A : BandMatrix W n)
    (hA : (shiftedPrincipalSubmatrix (boxIntervalSiteEmbedding W s hr) z A).det≠0) :
    (shiftedPrincipalSubmatrix (boxIntervalSiteEmbedding W s hr) z (blockConjugation U A))⁻¹ =
      blockConjugation (fun b ↦ U (boxIntervalBlockEmbedding s hr b))
        (shiftedPrincipalSubmatrix (boxIntervalSiteEmbedding W s hr) z A)⁻¹ := by
  let E := boxIntervalSiteEmbedding W s hr
  let V (b : Fin r) := U (boxIntervalBlockEmbedding s hr b)
  change (shiftedBandMatrix ((blockConjugation U A).submatrix E E) z)⁻¹ =
    blockConjugation V (shiftedBandMatrix (A.submatrix E E) z)⁻¹
  rw [blockConjugation_submatrix_interval,shiftedBandMatrix_blockConjugation V
    (fun b ↦ hU (boxIntervalBlockEmbedding s hr b))]
  exact inv_blockConjugation V (fun b ↦ hU (boxIntervalBlockEmbedding s hr b)) _ hA

theorem twoSidedDirection_eq_unitaryEntry (j : Fin W) (u v : Fin W → ℂ)
    (U V : Matrix (Fin W) (Fin W) ℂ)
    (hu : ∀ k, U j k=conj (u k)) (hv : ∀ k, V j k=conj (v k))
    (M : Matrix (Fin W) (Fin W) ℂ) :
    (U*M*Vᴴ) j j=directionInner u (M*ᵥv) := by
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,hu,hv,directionInner,Matrix.mulVec,dotProduct]

end NHBandPoisson
