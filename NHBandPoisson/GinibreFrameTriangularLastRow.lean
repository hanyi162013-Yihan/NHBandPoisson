module

public import NHBandPoisson.GinibreHermitianBorder
public import NHBandPoisson.GinibrePositiveFrameSmoothAction

/-! The triangular chart is obtained by adjoining its final shear row and log-diagonal. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k
local notation "J" => I ⊕ Fin 1
local notation "M" => Matrix I I ℂ
local notation "S" => Matrix J J ℂ
local notation "X" => HermitianMatrixCoordinates k
local notation "Y" => HermitianMatrixCoordinates (k+1)

theorem ginibreFrameTriangular_splitLast (a : ℝ) (z : I → ℂ) (x : X) :
    let e : J ≃ Fin (k+1) := finSumFinEquiv
    let y := (hermitianLastCoordinateSplitEquiv k).symm (a,(z,x))
    let B := ginibreFrameTriangular x
    (ginibreFrameTriangular y).submatrix e e =
      Matrix.fromBlocks B 0 (Matrix.replicateRow (Fin 1) (star z ᵥ* B))
        (Matrix.diagonal fun _ : Fin 1 ↦ (Real.exp (a/2):ℂ)) := by
  intro e y B
  let A := ginibreFrameTriangular y
  let N := ginibreFrameShear x
  let L := Matrix.replicateRow (Fin 1) (star z)
  let D := Matrix.diagonal fun _ : Fin 1 ↦ (Real.exp (a/2):ℂ)
  let F : S := Matrix.fromBlocks B 0 (L*B) D
  have he₁ (i : I) : e (.inl i)=i.castSucc := rfl
  have he₂ (i : Fin 1) : e (.inr i)=Fin.last k := Fin.ext (by
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    rfl)
  have h := (hermitianLastCoordinateSplitEquiv k).apply_symm_apply (a,(z,x))
  change hermitianLastCoordinateSplitEquiv k y=(a,(z,x)) at h
  rw [hermitianLastCoordinateSplitEquiv_apply] at h
  have hd := congrArg Prod.fst h
  have hw (i : I) := congrArg (fun p : ℝ × ((I → ℂ) × X) ↦ p.2.1 i) h
  have hx₁ (i : I) := congrArg (fun p : ℝ × ((I → ℂ) × X) ↦ p.2.2.1 i) h
  have hx₂ (p : FlagLowerEntry k) := congrArg (fun t : ℝ × ((I → ℂ) × X) ↦ t.2.2.2 p) h
  have hN : (ginibreFrameShear y).submatrix e e=Matrix.fromBlocks N 0 L 0 := by
    ext (i|i) (j|j)
    · by_cases hij : j < i
      · have hij' : j.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hij
        simp only [Matrix.submatrix_apply,he₁,Matrix.fromBlocks_apply₁₁]
        change (if h : j.castSucc < i.castSucc then conj (y.2 ⟨j.castSucc,i.castSucc,h⟩) else 0)=
          (if h : j < i then conj (x.2 ⟨j,i,h⟩) else 0)
        rw [dite_eq_left hij',dite_eq_left hij]
        exact congrArg (star : ℂ → ℂ) (hx₂ ⟨j,i,hij⟩)
      · simp [Matrix.submatrix_apply,he₁,ginibreFrameShear,N,hij]
    · rw [Matrix.submatrix_apply,he₁,he₂,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply]
      exact ginibreFrameShear_lower y (Fin.castSucc_lt_last i)
    · rw [Matrix.submatrix_apply,he₂,he₁,Matrix.fromBlocks_apply₂₁]
      change (if h : j.castSucc < Fin.last k then conj (y.2 ⟨j.castSucc,Fin.last k,h⟩) else 0)=_
      rw [dite_eq_left (Fin.castSucc_lt_last j)]
      exact congrArg (star : ℂ → ℂ) (hw j)
    · rw [Matrix.submatrix_apply,he₂,he₂,ginibreFrameShear_diag,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply]
  have hD : (ginibreFrameDiagonal y).submatrix e e=Matrix.fromBlocks (ginibreFrameDiagonal x) 0 0 D := by
    ext (i|i) (j|j)
    · by_cases hij : i=j
      · subst j
        have hxi : y.1 i.castSucc=x.1 i := hx₁ i
        simp [ginibreFrameDiagonal,he₁,hxi]
      · have h' : i.castSucc≠j.castSucc := fun h ↦ hij (Fin.castSucc_inj.mp h)
        simp [ginibreFrameDiagonal,he₁,hij,h']
    · simp [ginibreFrameDiagonal,he₁,he₂,Fin.castSucc_ne_last]
    · simp [ginibreFrameDiagonal,he₁,he₂,Ne.symm (Fin.castSucc_ne_last j)]
    · have hij : i=j := Subsingleton.elim _ _
      subst j
      have hY : y.1 (Fin.last k)=a := hd
      simp [ginibreFrameDiagonal,D,he₂,hY]
  let P := ((1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ)-ginibreFrameShear y).submatrix e e
  have hP : P=Matrix.fromBlocks (1-N) 0 (-L) 1 := by
    dsimp only [P]
    rw [Matrix.submatrix_sub]
    change (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ).submatrix e e-
      (ginibreFrameShear y).submatrix e e=_
    rw [Matrix.submatrix_one_equiv,hN]
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]
  have hF : P*F=Matrix.fromBlocks (ginibreFrameDiagonal x) 0 0 D := by
    rw [hP]
    dsimp only [F]
    rw [Matrix.fromBlocks_multiply]
    simp [N,B,one_sub_ginibreFrameShear_mul_triangular]
  have hEq : P*(A.submatrix e e)=P*F := by
    rw [hF,← hD]
    dsimp only [P]
    rw [Matrix.submatrix_mul_equiv _ _ e e e]
    exact congrArg (fun A : Matrix (Fin (k+1)) (Fin (k+1)) ℂ ↦ A.submatrix e e)
      (one_sub_ginibreFrameShear_mul_triangular y)
  have hU : IsUnit P := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    change IsUnit (((1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ)-ginibreFrameShear y).submatrix e e).det
    rw [Matrix.det_submatrix_equiv_self,det_one_sub_ginibreFrameShear]
    exact isUnit_one
  have hEq' := hU.mul_left_cancel hEq
  exact hEq'

end NHBandPoisson
