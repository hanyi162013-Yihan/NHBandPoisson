module

public import NHBandPoisson.GaussianConstraintGraphDensity
public import NHBandPoisson.GinibreFrameCyclicRowBounds
public import NHBandPoisson.GinibreFrameClosingRow

/-! The linear Gaussian constraint graph is the actual closed
triangular row after the preceding rows and diagonals are frozen. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Kronecker

namespace NHBandPoisson

def ginibreFrameGaussianRowIndex (n k : ℕ) :
    (Fin n × Fin k) ⊕ Fin k ≃ Fin (n+1) × Fin k where
  toFun
    | .inl p => (p.1.castSucc,p.2)
    | .inr j => (Fin.last n,j)
  invFun p := Fin.lastCases (Sum.inr p.2) (fun i ↦ Sum.inl (i,p.2)) p.1
  left_inv := by
    intro a
    cases a <;> simp
  right_inv := by
    rintro ⟨i,j⟩
    refine Fin.lastCases ?_ (fun b ↦ ?_) i <;> simp

variable {n k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "F" => Fin n × I
local notation "X" => HermitianMatrixCoordinates k
local notation "M" => Matrix I I ℂ

def ginibreFrameExtendedUpperRow (a : Fin n → ℝ) (x : Fin n → X) (z : Fin n → I → ℂ)
    (p : J × I) : ℂ :=
  ((hermitianLastCoordinateSplitEquiv k) (ginibreFrameExtendClosedRow a x z p.1)).2.1 p.2

theorem ginibreFrameExtendedUpperRow_constraint (a : Fin n → ℝ) (x : Fin n → X)
    (z : Fin n → I → ℂ) :
    ginibreRowConstraintMatrix (ginibreFrameClosingRowWeight a x) *ᵥ ginibreFrameExtendedUpperRow a x z=0 := by
  let E := ginibreFrameClosingRowWeight a x
  let η : J → I → ℂ := Fin.snoc (α:=fun _ ↦ I → ℂ) (fun i ↦ star (z i)) (-∑ i, star (z i))
  let s := ginibreFrameRowMeanShift E η
  have hE : IsUnit (∑ i, E i).det := isUnit_det_sum_ginibreFrameClosingRowWeight a x
  have h := congrArg star (ginibreFrameRowMeanShift_closes E η hE)
  change star (∑ i, (η i+s) ᵥ* E i)=star (0:I → ℂ) at h
  simp only [star_sum,Matrix.star_vecMul,star_zero] at h
  rw [ginibreRowConstraintMatrix_mulVec]
  have hRow (i : J) : (fun b ↦ ginibreFrameExtendedUpperRow a x z (i,b))=star (η i+s) := by
    funext b
    unfold ginibreFrameExtendedUpperRow ginibreFrameExtendClosedRow
    rw [MeasurableEquiv.apply_symm_apply]
  simp_rw [hRow]
  exact h

def ginibreFrameClosingGaussianConstraint (a : Fin n → ℝ) (x : Fin n → X) :
    Matrix I (F ⊕ I) ℂ :=
  (ginibreRowConstraintMatrix (ginibreFrameClosingRowWeight a x)).submatrix id
    (ginibreFrameGaussianRowIndex n k)

theorem isUnit_det_ginibreFrameClosingGaussianConstraint_terminal (a : Fin n → ℝ) (x : Fin n → X) :
    IsUnit (ginibreFrameClosingGaussianConstraint a x).toCols₂.det := by
  let E := ginibreFrameClosingRowWeight a x
  have hA : (ginibreFrameClosingGaussianConstraint a x).toCols₂=(E (Fin.last n))ᴴ := by
    ext i j
    simp [ginibreFrameClosingGaussianConstraint,ginibreFrameGaussianRowIndex,
      ginibreRowConstraintMatrix,Matrix.conjTranspose_apply,E]
  have hT := ginibreFrameClosingRowWeight_lower_and_diag a x (Fin.last n)
  rw [hA,Matrix.det_conjTranspose,Matrix.det_of_isLowerTriangular _ hT.1]
  exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
    rw [hT.2]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)))

theorem ginibreFrameExtendedUpperRow_eq_gaussianConstraintGraph (a : Fin n → ℝ) (x : Fin n → X)
    (z : Fin n → I → ℂ) :
    let A := ginibreFrameClosingGaussianConstraint a x
    let e := ginibreFrameGaussianRowIndex n k
    gaussianConstraintGraphEmbedding A *ᵥ (fun p : F ↦ ginibreFrameClosingUpperRowShift a x z p.1 p.2) =
      ginibreFrameExtendedUpperRow a x z ∘ e := by
  intro A e
  let y := ginibreFrameExtendedUpperRow a x z ∘ e
  have h := ginibreFrameExtendedUpperRow_constraint a x z
  have hY : A *ᵥ y=0 := by
    funext i
    change ∑ p : F ⊕ I, ginibreRowConstraintMatrix (ginibreFrameClosingRowWeight a x) i (e p)*
      ginibreFrameExtendedUpperRow a x z (e p)=0
    rw [Equiv.sum_comp e (fun p ↦ ginibreRowConstraintMatrix (ginibreFrameClosingRowWeight a x) i p*
      ginibreFrameExtendedUpperRow a x z p)]
    exact congrFun h i
  have hFree : gaussianConstraintFreeReadout *ᵥ y =
      fun p : F ↦ ginibreFrameClosingUpperRowShift a x z p.1 p.2 := by
    rw [gaussianConstraintFreeReadout,Matrix.fromCols_mulVec,Matrix.one_mulVec,Matrix.zero_mulVec,add_zero]
    funext ⟨i,j⟩
    change ginibreFrameExtendedUpperRow a x z (i.castSucc,j)=_
    unfold ginibreFrameExtendedUpperRow
    rw [ginibreFrameExtendClosedRow_castSucc,MeasurableEquiv.apply_symm_apply]
  rw [← hFree]
  exact gaussianConstraintGraphEmbedding_mulVec_of_closed A
    (isUnit_det_ginibreFrameClosingGaussianConstraint_terminal a x) y hY

end NHBandPoisson
