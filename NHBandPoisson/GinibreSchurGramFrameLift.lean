module

public import NHBandPoisson.SchurFlagPolarColumns
public import NHBandPoisson.GinibreSimplexSchurIntegral
public import NHBandPoisson.GinibreRetainedGramMoment

/-! Every positive normalized block Gram field is realized by an
orthonormal frame with the prescribed number of rows in each block. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "R" => F⊕Fin m
local notation "M" => Matrix F F ℂ

theorem ginibreGramBlockAmplitude_row_root (B : J→M) (i : J) (hB : (B i).PosDef) :
    let Q := ginibreGramBlockAmplitude B
    (ginibreRingBlockRows Q i).PosDef ∧
      (ginibreRingBlockRows Q i)ᴴ*ginibreRingBlockRows Q i=B i := by
  intro Q
  obtain ⟨S,hS,hSS⟩ := exists_posDef_squareRoot hB
  have hRoot : ginibreRingBlockRows Q i=S := by
    change CFC.sqrt (B i)=S
    rw [← hSS,CFC.sqrt_mul_self S hS.posSemidef.nonneg]
  rw [hRoot,hS.isHermitian.eq,hSS]
  exact ⟨hS,rfl⟩

set_option maxHeartbeats 3500000 in
theorem exists_schurFlagUnitaryColumns_for_gram_field
    (d : R≃Site (k+n) (l+1)) (B : J→M)
    (hB : ∀ i,(B i).PosSemidef) (hSum : (∑ i,B i)=1) :
    ∃ u : ComplexUnitary R,schurFlagRingBlockMass d (schurFlagUnitaryColumns u)=B := by
  let e : F⊕Fin n≃Fin (k+n) := finSumFinEquiv
  let S (i : J) := CFC.sqrt (B i)
  let P (i : J) := Matrix.fromRows (S i) (0 : Matrix (Fin n) F ℂ)
  let V : Matrix R F ℂ := fun a b ↦ P (d a).1 (e.symm (d a).2) b
  have hRoots (i : J) : (S i)ᴴ*S i=B i := by
    have h := CFC.sqrt_nonneg (B i)
    rw [show (S i)ᴴ=S i from h.isSelfAdjoint]
    exact CFC.sqrt_mul_sqrt_self (B i) (hB i).nonneg
  have hSite (i : J) : schurFlagRingBlockMass d V i=B i := by
    let f := schurFlagRingBlockEmbedding d i
    let A := flagActiveRows f
    have hGram : schurFlagRingBlockMass d V i=(A*V)ᴴ*(A*V) := by
      unfold schurFlagRingBlockMass flagConstraintCovariance
      simp only [f,A,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    have hRows : A*V=(P i).submatrix e.symm id := by
      unfold A
      rw [flagActiveRows_mul]
      ext a b
      change P (d (d.symm (i,a))).1 (e.symm (d (d.symm (i,a))).2) b=P i (e.symm a) b
      rw [d.apply_symm_apply]
    rw [hGram,hRows,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
    unfold P
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromRows,
      Matrix.conjTranspose_zero,Matrix.zero_mul,add_zero]
    exact hRoots i
  have hV : Vᴴ*V=1 := by
    rw [← sum_schurFlagRingBlockMass d V]
    simp_rw [hSite]
    exact hSum
  obtain ⟨u,hu⟩ := exists_schurFlagUnitaryColumns_eq V hV
  exact ⟨u,hu.symm ▸ funext hSite⟩


theorem exists_ginibreGramBlockAmplitude_squareRoots
    (d : R≃Site (k+n) (l+1)) (B : J→M)
    (hB : ∀ i,(B i).PosDef) (hSum : (∑ i,B i)=1) :
    ∃ u : ComplexUnitary R,schurFlagRingBlockMass d (schurFlagUnitaryColumns u)=B ∧
      ∀ i,
        let Q := ginibreGramBlockAmplitude B
        let S := ginibreRingBlockRows Q i
        S.PosDef ∧ S*S=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
          ∀ a b,Q (i,a) b=S a b := by
  obtain ⟨u,hu⟩ := exists_schurFlagUnitaryColumns_for_gram_field d B
    (fun i ↦ (hB i).posSemidef) hSum
  refine ⟨u,hu,fun i ↦ ?_⟩
  intro Q S
  obtain ⟨hPos,hGram⟩ := ginibreGramBlockAmplitude_row_root B i (hB i)
  refine ⟨hPos,?_,fun _ _ ↦ rfl⟩
  rw [hu]
  change Sᴴ*S=B i at hGram
  rwa [show Sᴴ=S from hPos.isHermitian.eq] at hGram

end NHBandPoisson
