module

public import NHBandPoisson.GinibrePivotComplement
public import NHBandPoisson.GinibreWeightedHaarFrameIntegral
public import NHBandPoisson.GinibreComplementBasisInvariance
public import NHBandPoisson.SchurFlagRingRedistributedFactors

/-! Measurable frame coordinates for the exact conditional Schur
determinant, with the positive block-mass square roots as amplitudes. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped MatrixOrder NNReal ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k n m : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J×F
local notation "P" => Fin (k*l)
local notation "R" => Fin k⊕Fin m
local notation "M" => Matrix F F ℂ

/-- The first block provides the pivot of the frame constraint. -/
def ginibreRingFramePivotLayout (l k : ℕ) : (Fin (l+1)×Fin k)≃Fin k⊕Fin (k*l) :=
  (Equiv.prodCongr ((finCongr (Nat.add_comm l 1)).trans finSumFinEquiv.symm) (Equiv.refl (Fin k))).trans
    ((Equiv.sumProdDistrib (Fin 1) (Fin l) (Fin k)).trans
      (Equiv.sumCongr (Equiv.uniqueProd (Fin k) (Fin 1)) ((Equiv.prodComm _ _).trans finProdFinEquiv)))

@[simp] theorem ginibreRingFramePivotLayout_symm_inl (a : F) :
    (ginibreRingFramePivotLayout l k).symm (.inl a)=(0,a) := by
  rfl

def ginibreRingFrameBlockRoot (d : R≃Site (k+n) (l+1)) (U : ComplexUnitary R) (i : J) : M :=
  CFC.sqrt (schurFlagRingBlockMass d (schurFlagUnitaryColumns U) i)

def ginibreRingCanonicalAmplitude (d : R≃Site (k+n) (l+1)) (U : ComplexUnitary R) :
    Matrix I F ℂ :=
  fun i a ↦ ginibreRingFrameBlockRoot d U i.1 i.2 a

def ginibreRingCanonicalComplement (d : R≃Site (k+n) (l+1)) (U : ComplexUnitary R) :
    Matrix I P ℂ :=
  ginibreFrameComplement (ginibreRingFramePivotLayout l k) (ginibreRingCanonicalAmplitude d U)

theorem measurable_ginibreRingCanonicalAmplitude (d : R≃Site (k+n) (l+1)) :
    Measurable (ginibreRingCanonicalAmplitude d) := by
  have hU : Continuous (schurFlagUnitaryColumns (k:=k) (m:=m)) := by
    apply continuous_pi
    intro r
    apply continuous_pi
    intro a
    change Continuous (fun g : ComplexUnitary R ↦ g.val r (.inl a))
    exact (continuous_apply (Sum.inl a)).comp ((continuous_apply r).comp continuous_subtype_val)
  apply Measurable.of_eval_matrix
  intro i a
  have hM := ((measurable_pi_apply i.1).comp (measurable_schurFlagRingBlockMass_field d)).comp hU.measurable
  exact (CFC.measurable_sqrt.comp hM).eval_matrix (i:=i.2) (j:=a)

theorem measurable_ginibreRingCanonicalComplement (d : R≃Site (k+n) (l+1)) :
    Measurable (ginibreRingCanonicalComplement d) :=
  measurable_ginibreFrameComplement _ (measurable_ginibreRingCanonicalAmplitude d)

theorem ginibreRingCanonicalComplement_isometry
    (d : R≃Site (k+n) (l+1)) (U : ComplexUnitary R) :
    (ginibreRingCanonicalComplement d U)ᴴ*ginibreRingCanonicalComplement d U=1 :=
  ginibreFrameComplement_isometry _ _

theorem ginibreRingCanonicalAmplitude_eq_of_blockRoot
    (d : R≃Site (k+n) (l+1)) (U : ComplexUnitary R)
    (Q : Matrix I F ℂ) (B : J→M)
    (hB : ∀ i, (B i).PosDef ∧ B i*B i=schurFlagRingBlockMass d (schurFlagUnitaryColumns U) i ∧
      ∀ a b, Q (i,a) b=B i a b) :
    ginibreRingCanonicalAmplitude d U=Q := by
  ext i a
  change ginibreRingFrameBlockRoot d U i.1 i.2 a=Q i a
  rw [ginibreRingFrameBlockRoot,CFC.sqrt_unique (hB i.1).2.1 (hB i.1).1.posSemidef.nonneg]
  exact ((hB i.1).2.2 i.2 a).symm

theorem ginibreRingFrameBlockRoot_properties
    (d : R≃Site (k+n) (l+1)) (U : ComplexUnitary R) (i : J)
    (h : (schurFlagRingBlockMass d (schurFlagUnitaryColumns U) i).PosDef) :
    (ginibreRingFrameBlockRoot d U i).PosDef ∧
      ginibreRingFrameBlockRoot d U i*ginibreRingFrameBlockRoot d U i=
        schurFlagRingBlockMass d (schurFlagUnitaryColumns U) i := by
  let A := schurFlagRingBlockMass d (schurFlagUnitaryColumns U) i
  let S := ginibreRingFrameBlockRoot d U i
  have hSq : S*S=A := CFC.sqrt_mul_sqrt_self A h.posSemidef.nonneg
  have hUnit := (Matrix.isUnit_iff_isUnit_det A).mp h.isUnit
  rw [← hSq,Matrix.det_mul] at hUnit
  have hP := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  exact ⟨hP.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det S).mpr
    (isUnit_of_mul_isUnit_left hUnit)),hSq⟩

set_option maxHeartbeats 3000000 in
theorem coe_toReal_schurFlagHaarDetMoment_eq_redistributed_canonical
    (d : R≃Site (k+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (hW : 0<k+n) (U : ComplexUnitary R)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns U) i).PosDef)
    (hPivot : ∀ r,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) p) (schurFlagUnitaryColumns U) r).det≠0)
    (z : F→ℂ) (v : FlagLowerEntry k→ℂ) :
    let W := ((k+n:ℕ):ℝ≥0)
    let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W k k)
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let Q := ginibreRingCanonicalAmplitude d U
    let V := ginibreRingCanonicalComplement d U
    let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q V
      (schurFlagUpperOfSpectral z v)
    let E (i : J) := Vᴴ*ginibreRingAmplitudeBlock i*V
    let B (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q V
    ((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) p (6*W)⁻¹ U z v).toReal:ℂ)=
      ∫ X : J→M, ∫ Y : J→ComplexUnitary F,
        ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E B ginibreRingOrdinaryWeight n
          (fun i ↦ X i*(Y i).val) (fun i ↦ (Y i).valᴴ) ∂μ ∂ν := by
  intro W ν μ Q V D E B
  obtain ⟨Q₀,V₀,S,hFrame,hS,hFac⟩ :=
    det_schurFlagRingGinibreDualityMatrix_ordinarySpecial_withFrame d U hMass
  have hQ : Q=Q₀ := ginibreRingCanonicalAmplitude_eq_of_blockRoot d U Q₀ S hS
  have hGram : Qᴴ*Q=1 := by
    rw [hQ]
    ext a b
    have h := congrFun (congrFun hFrame (.inl a)) (.inl b)
    simpa only [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromRows_mul_fromCols,Matrix.fromBlocks_apply₁₁,Matrix.one_apply,Sum.inl.injEq] using h
  let e := ginibreRingFramePivotLayout l k
  have hRoot := (ginibreRingFrameBlockRoot_properties d U 0 (hMass 0)).1
  have hMat : Qᴴ.submatrix id (e.symm ∘ Sum.inl)=ginibreRingFrameBlockRoot d U 0 := by
    ext a b
    have hH := congrFun (congrFun hRoot.isHermitian.eq a) b
    simpa only [Matrix.submatrix_apply,Matrix.conjTranspose_apply,Function.comp_apply,id_eq,
      e,ginibreRingFramePivotLayout_symm_inl,Q,ginibreRingCanonicalAmplitude] using hH
  have hP : IsUnit (Qᴴ.submatrix id (e.symm ∘ Sum.inl)).det := hMat ▸
    (Matrix.isUnit_iff_isUnit_det _).mp hRoot.isUnit
  have hV : (Matrix.fromCols Q V)ᴴ*Matrix.fromCols Q V=1 :=
    ginibreFrameComplement_frameGram e Q hGram hP
  have hFrame' : (Matrix.fromCols Q V₀)ᴴ*Matrix.fromCols Q V₀=1 := by
    rw [hQ]
    exact hFrame
  have hSame := ginibreProjectedFlagDualMatrix_det_sameFrame e ginibreRingAmplitudeBlock
    ginibreRingAmplitudeActive Q V₀ V hFrame' hV (schurFlagUpperOfSpectral z v) z
  have hNew (ξ : J×(F×F)→ℂ) :
      (schurFlagRingGinibreDualityMatrix d U z v ξ).det =
        (ginibreProjectedFlagDualMatrix ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q V
          (schurFlagUpperOfSpectral z v) z ξ).det *
          ∏ i : J,(ginibreOrdinaryCoordinateMatrix z (fun j ↦ ginibreRingOrdinaryWeight j i) i ξ).det^n := by
    rw [hSame ξ,hQ]
    exact hFac z v ξ
  rw [coe_toReal_schurFlagHaarDetMoment_eq_ginibreDuality d p hW U z v hPivot]
  simp_rw [hNew,ginibreProjectedFlagDualMatrix]
  have hw : 0<W := by
    change (0:ℝ≥0)<((k+n:ℕ):ℝ≥0)
    exact_mod_cast hW
  exact integral_ginibreFactoredGaussian_eq_redistributed W hw D z E B ginibreRingOrdinaryWeight n

end NHBandPoisson
