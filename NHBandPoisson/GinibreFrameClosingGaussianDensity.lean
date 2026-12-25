module

public import NHBandPoisson.GinibreCyclicRowQuadratic
public import NHBandPoisson.GaussianProperComplexDensityReindex

/-! The Gaussian density factorization applies pointwise to the exact
closed shear row in its natural triangular coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder Kronecker

namespace NHBandPoisson

def ginibreComplexVectorRealification {I : Type*} [Fintype I] (z : I → ℂ) :
    EuclideanSpace ℝ (I × Fin 2) :=
  WithLp.toLp 2 (fun p ↦ if p.2=0 then (z p.1).re else (z p.1).im)

theorem gaussianMatrixReadout_realification_eq {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℂ) (z : J → ℂ) :
    gaussianMatrixReadout (gaussianComplexMatrixRealification A) (ginibreComplexVectorRealification z) =
      ginibreComplexVectorRealification (A *ᵥ z) := by
  apply WithLp.ofLp_injective
  funext ⟨i,t⟩
  change gaussianMatrixReadout (gaussianComplexMatrixRealification A) (ginibreComplexVectorRealification z)
      (i,t)=_
  rw [gaussianMatrixReadout_eval]
  fin_cases t <;>
    simp [ginibreComplexVectorRealification,gaussianComplexMatrixRealification,
      Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.re_sum,Complex.im_sum,
      Complex.mul_re,Complex.mul_im,-Finset.sum_sub_distrib] <;>
    (apply Finset.sum_congr rfl
     intro j _
     ring)

variable {n k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "F" => Fin n × I
local notation "X" => HermitianMatrixCoordinates k
local notation "M" => Matrix I I ℂ

def ginibreFrameReindexedRowCovariance (K : Matrix J J ℂ) : Matrix (F ⊕ I) (F ⊕ I) ℂ :=
  (K ⊗ₖ (1:M)).submatrix (ginibreFrameGaussianRowIndex n k) (ginibreFrameGaussianRowIndex n k)

def ginibreFrameConditionalRowCovariance (K : Matrix J J ℂ) (a : Fin n → ℝ) (x : Fin n → X) :
    Matrix F F ℂ :=
  let S := ginibreFrameReindexedRowCovariance K
  let A := ginibreFrameClosingGaussianConstraint a x
  let P := gaussianConstraintResidual S A
  let B : Matrix F (F ⊕ I) ℂ := gaussianConstraintFreeReadout
  B*(P*S*Pᴴ)*Bᴴ

theorem gaussianConstraintCovariance_ginibreFrameReindexedRowCovariance
    (K : Matrix J J ℂ) (a : Fin n → ℝ) (x : Fin n → X) :
    gaussianConstraintCovariance (ginibreFrameReindexedRowCovariance K)
        (ginibreFrameClosingGaussianConstraint a x) =
      gaussianConstraintCovariance (K ⊗ₖ (1:M))
        (ginibreRowConstraintMatrix (ginibreFrameClosingRowWeight a x)) := by
  unfold gaussianConstraintCovariance ginibreFrameReindexedRowCovariance ginibreFrameClosingGaussianConstraint
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rfl

theorem ginibreFrameClosingGaussianDensity_action_factor {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (a : Fin n → ℝ) (x : Fin n → X) (z : Fin n → I → ℂ) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let S := ginibreFrameReindexedRowCovariance K
    let Q := gaussianConstraintCovariance S (ginibreFrameClosingGaussianConstraint a x)
    let C := ginibreFrameConditionalRowCovariance K a x
    let u := ginibreComplexVectorRealification (ginibreFrameExtendedUpperRow a x z)
    let v := ginibreComplexVectorRealification (fun p : F ↦ ginibreFrameClosingUpperRowShift a x z p.1 p.2)
    gaussianProperComplexDensity (K ⊗ₖ (1:M)) 0 * Real.exp (-W*ginibreCyclicShearRowEnergy q u) =
      ‖(ginibreFrameClosingGaussianConstraint a x).toCols₂.det‖^2 *
        gaussianProperComplexDensity Q 0 * gaussianProperComplexDensity C v := by
  intro K S Q C u v
  let e := ginibreFrameGaussianRowIndex n k
  let A := ginibreFrameClosingGaussianConstraint a x
  let T := gaussianConstraintGraphEmbedding A
  have hK : K.PosDef := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hS : S.PosDef := (hK.kronecker (Matrix.PosDef.one : (1:M).PosDef)).submatrix e.injective
  have hQ : Q.PosDef := by
    change (gaussianConstraintCovariance (ginibreFrameReindexedRowCovariance K) A).PosDef
    rw [gaussianConstraintCovariance_ginibreFrameReindexedRowCovariance]
    exact (ginibreFrameFrozenRow_regression K hK a x).1
  have hA := isUnit_det_ginibreFrameClosingGaussianConstraint_terminal a x
  have hFact := gaussianProperComplexDensity_graph_factor hS A hA hQ v
  have hTV : gaussianMatrixReadout (gaussianComplexMatrixRealification T) v =
      ginibreComplexVectorRealification (ginibreFrameExtendedUpperRow a x z ∘ e) := by
    unfold v
    rw [gaussianMatrixReadout_realification_eq]
    exact congrArg ginibreComplexVectorRealification
      (ginibreFrameExtendedUpperRow_eq_gaussianConstraintGraph a x z)
  change gaussianProperComplexDensity S (gaussianMatrixReadout
    (gaussianComplexMatrixRealification T) v)=_ at hFact
  rw [hTV] at hFact
  have hR := gaussianProperComplexDensity_submatrix_equiv e (K ⊗ₖ (1:M))
    (ginibreComplexVectorRealification (ginibreFrameExtendedUpperRow a x z ∘ e))
  have hLeft : gaussianProperComplexDensity S
      (ginibreComplexVectorRealification (ginibreFrameExtendedUpperRow a x z ∘ e)) =
        gaussianProperComplexDensity (K ⊗ₖ (1:M)) u := by
    let f := e.prodCongr (Equiv.refl (Fin 2))
    have hU : (WithLp.toLp 2 (fun p : (J × I) × Fin 2 ↦
        ginibreComplexVectorRealification (ginibreFrameExtendedUpperRow a x z ∘ e) (f.symm p)) :
        EuclideanSpace ℝ ((J × I) × Fin 2))=u := by
      apply WithLp.ofLp_injective
      funext ⟨i,t⟩
      simp [ginibreComplexVectorRealification,u,f,Equiv.prodCongr_symm]
    exact hR.trans (congrArg (gaussianProperComplexDensity (K ⊗ₖ (1:M))) hU)
  rw [hLeft,gaussianProperComplexDensity_cyclicRow_eq_weight hq hδ hδ' hBulk hW] at hFact
  exact hFact

end NHBandPoisson
