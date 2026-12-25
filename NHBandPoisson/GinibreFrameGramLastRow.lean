module

public import NHBandPoisson.GinibreFrameTriangularLastRow

/-! Gram matrices of the triangular chart are the successive Schur extensions. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k
local notation "J" => I ⊕ Fin 1
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates k
local notation "Y" => HermitianMatrixCoordinates (k+1)

def ginibreFrameGramCoordinates (x : X) : X :=
  hermitianMatrixReadout (ginibreFrameTriangular x*(ginibreFrameTriangular x)ᴴ)

theorem hermitianMatrixOfCoordinates_ginibreFrameGramCoordinates (x : X) :
    hermitianMatrixOfCoordinates (ginibreFrameGramCoordinates x) =
      ginibreFrameTriangular x*(ginibreFrameTriangular x)ᴴ :=
  hermitianMatrixOfCoordinates_readout _ (Matrix.isHermitian_mul_conjTranspose_self _)

theorem continuous_ginibreFrameTriangular_allRanks : Continuous (ginibreFrameTriangular (k:=k)) := by
  cases k with
  | zero =>
    have he : ginibreFrameTriangular (k:=0)=fun _ ↦ 1 := funext fun _ ↦ Subsingleton.elim _ _
    rw [he]
    exact continuous_const
  | succ k => exact (contDiff_ginibreFrameTriangular (k:=k) 0).continuous

theorem measurable_ginibreFrameGramCoordinates : Measurable (ginibreFrameGramCoordinates (k:=k)) :=
  (continuous_hermitianMatrixReadout k).measurable.comp
    (continuous_ginibreFrameTriangular_allRanks.matrix_mul
      continuous_ginibreFrameTriangular_allRanks.matrix_conjTranspose).measurable

theorem posDef_ginibreFrameGramCoordinates (x : X) :
    (hermitianMatrixOfCoordinates (ginibreFrameGramCoordinates x)).PosDef := by
  rw [hermitianMatrixOfCoordinates_ginibreFrameGramCoordinates]
  simpa only [Matrix.mul_one,Matrix.star_eq_conjTranspose] using
    (isUnit_ginibreFrameTriangular x).posDef_star_right_conjugate_iff.mpr
      (Matrix.PosDef.one : (1:M).PosDef)

theorem det_re_ginibreFrameGramCoordinates (x : X) :
    (hermitianMatrixOfCoordinates (ginibreFrameGramCoordinates x)).det.re = Real.exp (∑ i, x.1 i) := by
  let A := ginibreFrameTriangular x
  let a := (∑ i, x.1 i)/2
  have hDet : A.det=(Real.exp a:ℂ) := by
    unfold A
    rw [Matrix.det_of_isLowerTriangular _ (ginibreFrameTriangular_lower x)]
    simp_rw [ginibreFrameTriangular_diag]
    rw [← Complex.ofReal_prod,← Real.exp_sum,← Finset.sum_div]
  rw [hermitianMatrixOfCoordinates_ginibreFrameGramCoordinates]
  change (A*Aᴴ).det.re=_
  rw [Matrix.det_mul,Matrix.det_conjTranspose,hDet]
  change ((Real.exp a:ℂ)*conj (Real.exp a:ℂ)).re=_
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,← Real.exp_add]
  congr 1
  unfold a
  ring

theorem ginibreFrameGramCoordinates_splitLast (a : ℝ) (z : I → ℂ) (x : X) :
    ginibreFrameGramCoordinates ((hermitianLastCoordinateSplitEquiv k).symm (a,(z,x))) =
      ginibreHermitianBorderCoordinates (ginibreFrameGramCoordinates x) z (Real.exp a) := by
  let e : J ≃ Fin (k+1) := finSumFinEquiv
  let y := (hermitianLastCoordinateSplitEquiv k).symm (a,(z,x))
  let b := ginibreFrameGramCoordinates x
  let B := ginibreFrameTriangular x
  let C := B*Bᴴ
  let L := Matrix.replicateRow (Fin 1) (star z)
  let W := Matrix.replicateCol (Fin 1) (C *ᵥ z)
  let D := Matrix.diagonal (fun _ : Fin 1 ↦ (Real.exp (a/2):ℂ))
  let F : Matrix J J ℂ := Matrix.fromBlocks B 0 (L*B) D
  let s := star z ⬝ᵥ C *ᵥ z
  have hF : (ginibreFrameTriangular y).submatrix e e=F := ginibreFrameTriangular_splitLast a z x
  have hL : Lᴴ=Matrix.replicateCol (Fin 1) z := by
    ext i j
    change star (star (z i))=z i
    exact star_star _
  have hW : C*Lᴴ=W := by
    rw [hL]
    rfl
  have hC : C.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
  have hs : (s.re:ℂ)=s := by
    have h := congrArg Complex.im (hC.star_dotProduct_mulVec_comm z z)
    change -s.im=s.im at h
    exact Complex.ext (by simp) (by simp only [Complex.ofReal_im]; linarith)
  have hLower : L*C=Wᴴ := by
    rw [← hW,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hC.eq]
  have hD : D*Dᴴ=Matrix.diagonal (fun _ : Fin 1 ↦ (Real.exp a:ℂ)) := by
    unfold D
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change (Real.exp (a/2):ℂ)*conj (Real.exp (a/2):ℂ)=(Real.exp a:ℂ)
    rw [Complex.conj_ofReal,← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    ring
  have hPivot : L*W+D*Dᴴ=Matrix.diagonal (fun _ : Fin 1 ↦ ((Real.exp a+s.re:ℝ):ℂ)) := by
    rw [hD]
    ext i j
    have hij : i=j := Subsingleton.elim _ _
    subst j
    simp only [Matrix.add_apply,Matrix.diagonal_apply_eq,Complex.ofReal_add,hs]
    change s+(Real.exp a:ℂ)=(Real.exp a:ℂ)+s
    exact add_comm _ _
  have hProd : F*Fᴴ=Matrix.fromBlocks C W Wᴴ
      (Matrix.diagonal (fun _ : Fin 1 ↦ ((Real.exp a+s.re:ℝ):ℂ))) := by
    dsimp only [F]
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,
      Matrix.conjTranspose_mul]
    have hAssoc : (L*B)*(Bᴴ*Lᴴ)=L*(C*Lᴴ) := by
      unfold C
      simp only [Matrix.mul_assoc]
    rw [hAssoc,← Matrix.mul_assoc B Bᴴ Lᴴ,Matrix.mul_assoc L B Bᴴ]
    change Matrix.fromBlocks C (C*Lᴴ) (L*C) (L*(C*Lᴴ)+D*Dᴴ)=_
    rw [hW,hLower,hPivot]
  apply (Function.LeftInverse.injective hermitianMatrixReadout_ofCoordinates)
  have hSub : Function.Injective
      (fun A : Matrix (Fin (k+1)) (Fin (k+1)) ℂ ↦ A.submatrix e e) := by
    intro A D h
    ext i j
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using
      congrArg (fun C : Matrix J J ℂ ↦ C (e.symm i) (e.symm j)) h
  apply hSub
  change ((hermitianMatrixOfCoordinates (ginibreFrameGramCoordinates y)).submatrix e e)=_
  rw [hermitianMatrixOfCoordinates_ginibreFrameGramCoordinates,← Matrix.submatrix_mul_equiv _ _ e e e,
    ← Matrix.conjTranspose_submatrix,hF,hProd]
  have hBorder := hermitianMatrixOfCoordinates_splitLast b (C *ᵥ z) (Real.exp a+s.re)
  change (hermitianMatrixOfCoordinates
    ((hermitianLastCoordinateSplitEquiv k).symm (Real.exp a+s.re,(C *ᵥ z,b)))).submatrix e e=_
    at hBorder
  rw [hermitianMatrixOfCoordinates_ginibreFrameGramCoordinates] at hBorder
  change Matrix.fromBlocks C W Wᴴ _ = _
  unfold ginibreHermitianBorderCoordinates
  rw [hermitianMatrixOfCoordinates_ginibreFrameGramCoordinates]
  exact hBorder.symm

end NHBandPoisson
