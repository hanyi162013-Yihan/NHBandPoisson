module

public import NHBandPoisson.GinibreFrameConditionedRowKernel
public import NHBandPoisson.GaussianConstraintGraphLaw
public import NHBandPoisson.GaussianProperComplexCovarianceBound
public import NHBandPoisson.EuclideanGaussianReindex

/-! Restoring the terminal row coordinate gives the full conditioned
Gaussian in site order, with a bound uniform in the frozen ranks. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder Kronecker NNReal

namespace NHBandPoisson

variable {n k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "F" => Fin n × I
local notation "X" => Fin n → HermitianMatrixCoordinates k
local notation "D" => Fin n → ℝ
local notation "U" => Fin n → I → ℂ
local notation "E" => EuclideanSpace ℝ (J × (I × Fin 2))

def ginibreFrameFullConditionedRowReadout (a : D) (x : X) (w : U) :
    EuclideanSpace ℝ ((F⊕I) × Fin 2) :=
  gaussianMatrixReadout (gaussianComplexMatrixRealification
    (gaussianConstraintGraphEmbedding (ginibreFrameClosingGaussianConstraint a x)))
    (ginibreComplexRowRealificationEquiv n k w)

theorem measurable_ginibreFrameFullConditionedRowReadout (a : D) (x : X) :
    Measurable (ginibreFrameFullConditionedRowReadout a x) :=
  (gaussianMatrixReadout _).continuous.measurable.comp (ginibreComplexRowRealificationEquiv n k).measurable

theorem map_ginibreFrameFullConditionedRowReadout (K : Matrix J J ℂ) (hK : K.PosDef)
    (a : D) (x : X) :
    let S := ginibreFrameReindexedRowCovariance (k:=k) K
    let A := ginibreFrameClosingGaussianConstraint a x
    let P := gaussianConstraintResidual S A
    (ginibreFrameConditionedRowKernel K hK (a,x)).map (ginibreFrameFullConditionedRowReadout a x) =
      gaussianProperComplex (P*S*Pᴴ) := by
  intro S A P
  let R := ginibreComplexRowRealificationEquiv n k
  let T := gaussianMatrixReadout (gaussianComplexMatrixRealification (gaussianConstraintGraphEmbedding A))
  have hA := isUnit_det_ginibreFrameClosingGaussianConstraint_terminal a x
  have hQ : (gaussianConstraintCovariance S A).PosDef := by
    rw [show gaussianConstraintCovariance S A=_ from
      gaussianConstraintCovariance_ginibreFrameReindexedRowCovariance K a x]
    exact (ginibreFrameFrozenRow_regression K hK a x).1
  have hS : S.PosDef := (hK.kronecker Matrix.PosDef.one).submatrix
    (ginibreFrameGaussianRowIndex n k).injective
  rw [ginibreFrameConditionedRowKernel_apply,Measure.map_map
    (measurable_ginibreFrameFullConditionedRowReadout a x) R.symm.measurable]
  have hFun : ginibreFrameFullConditionedRowReadout a x ∘ R.symm = T := by
    funext z
    simp [ginibreFrameFullConditionedRowReadout,R,T,A]
  rw [hFun]
  exact map_gaussianProperComplex_freeConstraintGraph S hS.posSemidef A hA
    ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit)

def ginibreFrameFullConditionedRowSiteIndex (n k : ℕ) :
    Fin (n+1) × (Fin k × Fin 2) ≃ ((Fin n × Fin k)⊕Fin k) × Fin 2 :=
  (Equiv.prodAssoc (Fin (n+1)) (Fin k) (Fin 2)).symm.trans
    (Equiv.prodCongr (ginibreFrameGaussianRowIndex n k).symm (Equiv.refl _))

def ginibreFrameFullConditionedRowSiteReadout (a : D) (x : X) (w : U) : E :=
  euclideanCoordinateReadout (ginibreFrameFullConditionedRowSiteIndex n k)
    (ginibreFrameFullConditionedRowReadout a x w)

theorem posSemidef_smul_one_sub_ginibreFrameReindexedRowCovariance
    {K : Matrix J J ℂ} {b : ℝ} (hK : ((b : ℂ) • 1 - K).PosSemidef) :
    ((b : ℂ) • 1 - ginibreFrameReindexedRowCovariance (k := k) K).PosSemidef := by
  let e := ginibreFrameGaussianRowIndex n k
  have h := hK.kronecker (Matrix.PosSemidef.one : (1 : Matrix I I ℂ).PosSemidef)
  have hKr : (((b : ℂ) • 1 - K) ⊗ₖ (1 : Matrix I I ℂ)) =
      (b : ℂ) • (1 : Matrix (J × I) (J × I) ℂ) - K ⊗ₖ (1 : Matrix I I ℂ) := by
    rw [← Matrix.one_kronecker_one]
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hKr] at h
  have hE : (((b : ℂ) • 1 - K ⊗ₖ (1 : Matrix I I ℂ)).submatrix e e) =
      (b : ℂ) • 1 - ginibreFrameReindexedRowCovariance (k := k) K := by
    ext i j
    change (b : ℂ) * (1 : Matrix (J × I) (J × I) ℂ) (e i) (e j) -
      ginibreFrameReindexedRowCovariance (k := k) K i j =
      (b : ℂ) * (1 : Matrix (F ⊕ I) (F ⊕ I) ℂ) i j -
        ginibreFrameReindexedRowCovariance (k := k) K i j
    have he := congrFun (congrFun (Matrix.submatrix_one_equiv (α := ℂ) e) i) j
    exact congrArg (fun z : ℂ ↦ (b : ℂ) * z - ginibreFrameReindexedRowCovariance (k := k) K i j) he
  exact hE ▸ h.submatrix e

theorem exists_map_ginibreFrameFullConditionedRowSiteReadout_covariance
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W)
    (a : D) (x : X) :
    let b := 3/(min (2/3:ℝ) (2*δ)*W)
    let K := ginibreCyclicComplexRowCovariance n q W
    let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
    ∃ C : Matrix (J × (I × Fin 2)) (J × (I × Fin 2)) ℝ,
      C.PosSemidef ∧ ((b/2:ℝ) • 1-C).PosSemidef ∧
        (ginibreFrameConditionedRowKernel K hK (a,x)).map
          (ginibreFrameFullConditionedRowSiteReadout a x)=multivariateGaussian (0:E) C := by
  intro b K hK
  let e := ginibreFrameGaussianRowIndex n k
  let S := ginibreFrameReindexedRowCovariance (k:=k) K
  let A := ginibreFrameClosingGaussianConstraint a x
  let P := gaussianConstraintResidual S A
  let Y := gaussianProperComplexRealCovariance (P*S*Pᴴ)
  let f := ginibreFrameFullConditionedRowSiteIndex n k
  have hS : S.PosDef := (hK.kronecker Matrix.PosDef.one).submatrix e.injective
  have hQ : (gaussianConstraintCovariance S A).PosDef := by
    rw [show gaussianConstraintCovariance S A=_ from
      gaussianConstraintCovariance_ginibreFrameReindexedRowCovariance K a x]
    exact (ginibreFrameFrozenRow_regression K hK a x).1
  have hRm := gaussianConstraintResidual_covariance_le hS.posSemidef hQ
  change (S-P*S*Pᴴ).PosSemidef at hRm
  have hKHi := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).2.2
  change ((b:ℂ) • 1-K).PosSemidef at hKHi
  have hY := posSemidef_smul_one_sub_ginibreFrameReindexedRowCovariance (k := k) hKHi
  have hR := hY.add hRm
  rw [sub_add_sub_cancel] at hR
  have hC := posSemidef_gaussianProperComplexRealCovariance
    (gaussianConstraintResidual_covariance_posSemidef hS.posSemidef A)
  change Y.PosSemidef at hC
  have hHi := (gaussianProperComplexRealCovariance_bound hR).submatrix f
  change (((b/2:ℝ) • 1-Y).submatrix f f).PosSemidef at hHi
  have hfE : (((b/2:ℝ) • 1-Y).submatrix f f)=((b/2:ℝ) • 1-Y.submatrix f f) := by
    ext i j
    change (b/2:ℝ)*(1:Matrix ((F⊕I)×Fin 2) ((F⊕I)×Fin 2) ℝ) (f i) (f j) -
      Y (f i) (f j) = (b/2:ℝ)*(1:Matrix (J×(I×Fin 2)) (J×(I×Fin 2)) ℝ) i j-Y (f i) (f j)
    have he := congrFun (congrFun (Matrix.submatrix_one_equiv (α:=ℝ) f) i) j
    exact congrArg (fun z : ℝ ↦ (b/2:ℝ)*z-Y (f i) (f j)) he
  rw [hfE] at hHi
  refine ⟨Y.submatrix f f,hC.submatrix f,hHi,?_⟩
  have h := map_ginibreFrameFullConditionedRowReadout K hK a x
  change _=gaussianProperComplex (P*S*Pᴴ) at h
  change (ginibreFrameConditionedRowKernel K hK (a,x)).map
    (euclideanCoordinateReadout f ∘ ginibreFrameFullConditionedRowReadout a x)=_
  rw [← Measure.map_map (euclideanCoordinateReadout f).continuous.measurable
    (measurable_ginibreFrameFullConditionedRowReadout a x),h]
  exact (measurePreserving_euclideanCoordinateReadout_multivariateGaussian f 0 hC).map_eq

end NHBandPoisson
