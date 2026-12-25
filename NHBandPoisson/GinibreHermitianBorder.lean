module

public import NHBandPoisson.HermitianLastCoordinateSplit
public import NHBandPoisson.HermitianConeMeasure

/-! A last-row Schur extension factors the determinant and the positive-cone constraint. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (k+1)
local notation "M" => Matrix I I ℂ
local notation "V" => (I → ℂ)
local notation "X" => HermitianMatrixCoordinates k

def ginibreHermitianBorderCoordinates (x : X) (z : V) (r : ℝ) :
    HermitianMatrixCoordinates (k+1) :=
  (hermitianLastCoordinateSplitEquiv k).symm
    (r+(star z ⬝ᵥ hermitianMatrixOfCoordinates x *ᵥ z).re,(hermitianMatrixOfCoordinates x *ᵥ z,x))

theorem hermitianMatrixOfCoordinates_splitLast (x : X) (w : V) (u : ℝ) :
    let e : I ⊕ Fin 1 ≃ J := finSumFinEquiv
    let y := (hermitianLastCoordinateSplitEquiv k).symm (u,(w,x))
    let B := Matrix.replicateCol (Fin 1) w
    (hermitianMatrixOfCoordinates y).submatrix e e =
      Matrix.fromBlocks (hermitianMatrixOfCoordinates x) B Bᴴ
        (Matrix.diagonal (fun _ : Fin 1 ↦ (u:ℂ))) := by
  intro e y B
  have he₁ (i : I) : e (.inl i)=i.castSucc := rfl
  have he₂ (i : Fin 1) : e (.inr i)=Fin.last k := Fin.ext (by
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    rfl)
  have h := (hermitianLastCoordinateSplitEquiv k).apply_symm_apply (u,(w,x))
  change hermitianLastCoordinateSplitEquiv k y=(u,(w,x)) at h
  rw [hermitianLastCoordinateSplitEquiv_apply] at h
  have hd := congrArg Prod.fst h
  have hw (i : I) := congrArg (fun p : ℝ × (V × X) ↦ p.2.1 i) h
  have hx₁ (i : I) := congrArg (fun p : ℝ × (V × X) ↦ p.2.2.1 i) h
  have hx₂ (p : FlagLowerEntry k) := congrArg (fun t : ℝ × (V × X) ↦ t.2.2.2 p) h
  ext (i|i) (j|j)
  · simp only [Matrix.submatrix_apply,he₁,Matrix.fromBlocks_apply₁₁]
    rcases lt_trichotomy i j with hij|rfl|hij
    · have hij' := Fin.castSucc_lt_castSucc_iff.mpr hij
      rw [hermitianMatrixOfCoordinates_above _ hij',hermitianMatrixOfCoordinates_above _ hij]
      exact hx₂ ⟨i,j,hij⟩
    · simp only [hermitianMatrixOfCoordinates_diag]
      exact congrArg Complex.ofReal (hx₁ i)
    · have hij' := Fin.castSucc_lt_castSucc_iff.mpr hij
      rw [hermitianMatrixOfCoordinates_below _ hij',hermitianMatrixOfCoordinates_below _ hij]
      exact congrArg (star : ℂ → ℂ) (hx₂ ⟨j,i,hij⟩)
  · simp only [Matrix.submatrix_apply,he₁,he₂,Matrix.fromBlocks_apply₁₂,B,Matrix.replicateCol_apply]
    rw [hermitianMatrixOfCoordinates_above _ (Fin.castSucc_lt_last i)]
    exact hw i
  · simp only [Matrix.submatrix_apply,he₁,he₂,Matrix.fromBlocks_apply₂₁,
      Matrix.conjTranspose_apply,B,Matrix.replicateCol_apply]
    rw [hermitianMatrixOfCoordinates_below _ (Fin.castSucc_lt_last j)]
    exact congrArg (star : ℂ → ℂ) (hw j)
  · have hij : i=j := Subsingleton.elim _ _
    subst j
    simp only [Matrix.submatrix_apply,he₂,Matrix.fromBlocks_apply₂₂,Matrix.diagonal_apply_eq,
      hermitianMatrixOfCoordinates_diag]
    exact congrArg Complex.ofReal hd

theorem det_posDef_ginibreHermitianBorder {x : X} (hx : (hermitianMatrixOfCoordinates x).PosDef)
    (z : V) (r : ℝ) :
    let C := hermitianMatrixOfCoordinates x
    let A := hermitianMatrixOfCoordinates (ginibreHermitianBorderCoordinates x z r)
    A.det=C.det*(r:ℂ) ∧ (A.PosDef ↔ 0<r) := by
  intro C A
  let e : I ⊕ Fin 1 ≃ J := finSumFinEquiv
  let B := Matrix.replicateCol (Fin 1) (C *ᵥ z)
  let s := star z ⬝ᵥ C *ᵥ z
  let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ ↦ ((r+s.re:ℝ):ℂ)
  let R : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ ↦ (r:ℂ)
  let _ : Invertible C := hx.isUnit.invertible
  have hB : C⁻¹*B = Matrix.replicateCol (Fin 1) z := by
    ext i j
    change (C⁻¹ *ᵥ (C *ᵥ z)) i=z i
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det _).mp hx.isUnit),
      Matrix.one_mulVec]
  have hs : (s.re:ℂ)=s := by
    have h := congrArg Complex.im (hx.isHermitian.star_dotProduct_mulVec_comm z z)
    change -s.im=s.im at h
    exact Complex.ext (by simp) (by simp only [Complex.ofReal_im]; linarith)
  have hBd : Bᴴ*(Matrix.replicateCol (Fin 1) z) = Matrix.diagonal (fun _ : Fin 1 ↦ s) := by
    ext i j
    have hij : i=j := Subsingleton.elim _ _
    subst j
    simp only [Matrix.diagonal_apply_eq]
    change star (C *ᵥ z) ⬝ᵥ z=s
    rw [star_dotProduct]
    exact hx.isHermitian.star_dotProduct_mulVec_comm z z
  have hCompl : D-Bᴴ*C⁻¹*B=R := by
    rw [Matrix.mul_assoc,hB,hBd]
    ext i j
    have hij : i=j := Subsingleton.elim _ _
    subst j
    simp only [Matrix.sub_apply,D,R,Matrix.diagonal_apply_eq,Complex.ofReal_add,hs]
    ring
  have hMat : A.submatrix e e=Matrix.fromBlocks C B Bᴴ D :=
    hermitianMatrixOfCoordinates_splitLast x (C *ᵥ z) (r+s.re)
  have hDet : A.det=C.det*(r:ℂ) := by
    rw [← Matrix.det_submatrix_equiv_self e,hMat,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,
      hCompl,Matrix.det_fin_one]
    change C.det * (Matrix.diagonal fun _ : Fin 1 ↦ (r:ℂ)) 0 0=C.det*(r:ℂ)
    rw [Matrix.diagonal_apply_eq]
  have hPSD : A.PosSemidef ↔ 0≤r := by
    rw [← Matrix.posSemidef_submatrix_equiv e,hMat,Matrix.PosDef.fromBlocks₁₁ B D hx,hCompl]
    simp [R,Matrix.posSemidef_diagonal_iff]
  refine ⟨hDet,?_⟩
  constructor
  · intro h
    refine lt_of_le_of_ne (hPSD.mp h.posSemidef) ?_
    intro he
    exact h.det_pos.ne' (by rw [hDet,← he,Complex.ofReal_zero,mul_zero])
  · intro hr
    refine ((hPSD.mpr hr.le).posDef_iff_det_ne_zero).mpr ?_
    rw [hDet]
    exact mul_ne_zero hx.det_pos.ne' (Complex.ofReal_ne_zero.mpr hr.ne')

end NHBandPoisson
