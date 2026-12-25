module

public import NHBandPoisson.CrossoverSchurPinGramCompression
public import NHBandPoisson.CrossoverSchurPinRadialEnvelope

/-! The upper block is a compression of an ambient block-diagonal
matrix. Its normalized Gram determinant separates over the radial
sites, with a loss depending only on the codimension. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "T" => Fin (k*l)
local notation "I" => J × F
local notation "M" => Matrix F F ℂ

theorem det_re_crossoverSchurPin_top_gram_le (z : F → ℂ) (A : M) (Q : Matrix I F ℂ) (U : Matrix I T ℂ)
    (X : J → M) (Y : J → ComplexUnitary F) (hAll : U*Uᴴ+Q*Qᴴ=1) :
    let C := crossoverSchurPinSpecialMatrix z A Q U X Y
    let B := C.toBlocks₁₂
    (1+B*Bᴴ).det.re ≤ ∏ i, (1+X i*(X i)ᴴ).det.re^k := by
  intro C B
  let V := U ⊗ₖ (1:M)
  let R (i : J) := X i*(Y i).val
  let Z := ∑ i : J, ginibreRingAmplitudeBlock (k:=k) i ⊗ₖ R i
  have ht : B= -(Vᴴ*Z*V) := by
    simp only [Z,V,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    ext p q
    simp only [C,B,crossoverSchurPinSpecialMatrix,ginibreFormalSpecialMatrix,Matrix.toBlocks_fromBlocks₁₂,
      Matrix.of_apply,RingHom.id_apply,Matrix.neg_apply,Matrix.sum_apply,Matrix.kroneckerMap_apply,R]
  have hproj : ((1:Matrix (I×F) (I×F) ℂ)-V*Vᴴ).PosSemidef := by
    have he : (Q*Qᴴ) ⊗ₖ (1:M) = 1-V*Vᴴ := by
      simp only [V,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]
      apply eq_sub_of_add_eq
      rw [← Matrix.add_kronecker,add_comm (Q*Qᴴ) (U*Uᴴ),hAll,Matrix.one_kronecker_one]
    exact he ▸ (Matrix.posSemidef_self_mul_conjTranspose Q).kronecker Matrix.PosSemidef.one
  rw [ht,Matrix.conjTranspose_neg,neg_mul_neg]
  apply (det_re_one_add_compressedGram_le V Z hproj).trans_eq
  let e := Equiv.prodComm I F
  let L := Matrix.blockDiagonal (fun p : I ↦ R p.1)
  have hZ : Z=L.submatrix e e := by
    ext p q
    rcases p with ⟨⟨i,a⟩,b⟩
    rcases q with ⟨⟨j,c⟩,d⟩
    change (∑ i : J, ginibreRingAmplitudeBlock i ⊗ₖ R i) ((i,a),b) ((j,c),d) =
      (if (i,a)=(j,c) then R i b d else 0)
    by_cases h : (i,a)=(j,c)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [Matrix.sum_apply,ginibreRingAmplitudeBlock,Matrix.kroneckerMap_apply,ite_mul]
    · simp [Matrix.sum_apply,ginibreRingAmplitudeBlock,Matrix.kroneckerMap_apply,h]
  have hgram : 1+Z*Zᴴ=(Matrix.blockDiagonal (fun p : I ↦ (1:M)+X p.1*(X p.1)ᴴ)).submatrix e e := by
    rw [hZ,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    rw [← Matrix.submatrix_one_equiv e]
    change (1+L*Lᴴ).submatrix e e = _
    apply congrArg (fun B ↦ Matrix.submatrix B e e)
    have hR (i : J) : R i*(R i)ᴴ=X i*(X i)ᴴ := by
      simp only [R,Matrix.conjTranspose_mul]
      rw [← Matrix.mul_assoc (X i*(Y i).val),Matrix.mul_assoc (X i),complexUnitary_mul_conjTranspose,Matrix.mul_one]
    have hblock : L*Lᴴ=Matrix.blockDiagonal (fun p : I ↦ X p.1*(X p.1)ᴴ) := by
      rw [show Lᴴ=Matrix.blockDiagonal (fun p : I ↦ (R p.1)ᴴ) from Matrix.blockDiagonal_conjTranspose _]
      rw [show L=Matrix.blockDiagonal (fun p : I ↦ R p.1) from rfl,← Matrix.blockDiagonal_mul]
      congr 1
      funext p
      exact hR p.1
    rw [hblock,← Matrix.blockDiagonal_one,← Matrix.blockDiagonal_add]
    rfl
  rw [hgram,Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal,Fintype.prod_prod_type]
  have hp (i : J) : ((1+X i*(X i)ᴴ).det.re:ℂ)=(1+X i*(X i)ᴴ).det := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp ((Matrix.PosSemidef.one.add (Matrix.posSemidef_self_mul_conjTranspose (X i))).det_nonneg)).2
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  conv_lhs => rw [show (∏ i : J, (1+X i*(X i)ᴴ).det^k)=((∏ i : J,(1+X i*(X i)ᴴ).det.re^k:ℝ):ℂ) by push_cast; simp only [hp]]
  exact Complex.ofReal_re _

end NHBandPoisson
