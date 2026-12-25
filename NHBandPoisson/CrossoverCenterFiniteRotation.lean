module

public import NHBandPoisson.CrossoverSpatialMarkedDensityInvariance
public import NHBandPoisson.SpectralRotation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Isometry

/-! Circular symmetry of the finite divided Schur response. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

local notation "R[" k "," m "]" => Fin k ⊕ Fin m

private theorem schurFlagUpperOfSpectral_smul {k : ℕ} (c : ℂ) (z : Fin k→ℂ)
    (v : FlagLowerEntry k→ℂ) :
    schurFlagUpperOfSpectral (c • z) (c • v)=c • schurFlagUpperOfSpectral z v := by
  rw [schurFlagUpperOfSpectral,schurFlagUpperOfSpectral,smul_add,map_smul,Matrix.diagonal_smul]

private theorem gaussianConstraintRowDensity_rotate {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (σ : ℝ≥0) (C : Matrix I K ℂ) (s : I→ℂ) (a : Circle) :
    gaussianConstraintRowDensity σ C ((a:ℂ) • s)=gaussianConstraintRowDensity σ C s := by
  have h : (a:ℂ)*star (a:ℂ)=1 := by
    change (a:ℂ)*(starRingEnd ℂ) (a:ℂ)=1
    simp only [Complex.mul_conj',Circle.norm_coe,Complex.ofReal_one,one_pow]
  unfold gaussianConstraintRowDensity
  rw [star_smul,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_smul,h,one_smul]

private theorem schurFlagSplitRowsMatrix_smul {k m : ℕ} (S : R[k,m]→R[k,m]→Prop) [DecidableRel S]
    (q : SchurFlagSupportedPivots (k:=k) S) (a : ℂ) (x : SchurFlagSplitRows S q) :
    schurFlagSplitRowsMatrix S q (a • x)=a • schurFlagSplitRowsMatrix S q x := by
  unfold schurFlagSplitRowsMatrix schurFlagSplitMatrix
  rw [smul_add]
  have h₁ : (fun r j ↦ (a • x) r (.inr j))=a • (fun r j ↦ x r (.inr j)) := rfl
  have h₂ : (fun r j ↦ (a • x) r (.inl j))=a • (fun r j ↦ x r (.inl j)) := rfl
  rw [h₁,h₂,map_smul,map_smul,map_smul]
  congr 1
  ext i j
  simp only [schurFlagInsertPivots,Matrix.smul_apply,Matrix.of_apply,
    LinearEquiv.symm_apply_apply,Pi.smul_apply]
  split_ifs <;> simp

private theorem schurFlagSpatialRegressionMatrix_rotate {k m : ℕ} (S : R[k,m]→R[k,m]→Prop)
    [DecidableRel S] (q : SchurFlagSupportedPivots (k:=k) S)
    (Q c : Matrix R[k,m] (Fin k) ℂ) (a : ℂ) (x : SchurFlagSplitRows S q) :
    schurFlagSpatialRegressionMatrix S q Q (a • c) (a • x)=a • schurFlagSpatialRegressionMatrix S q Q c x := by
  unfold schurFlagSpatialRegressionMatrix
  rw [← schurFlagSplitRowsMatrix_smul]
  congr 1
  funext i
  have hc : (a • c) i = a • c i := rfl
  simp only [schurFlagSpatialRegressionRows,Pi.smul_apply,hc,gaussianConstraintLift,
    Matrix.mulVec_smul,smul_add,smul_sub]

private theorem schurFlagUnitaryComplementDetWeight_rotate {k m : ℕ}
    (u : ComplexUnitary R[k,m]) (z : Fin k→ℂ) (a : Circle) (X : Matrix R[k,m] R[k,m] ℂ) :
    schurFlagUnitaryComplementDetWeight u ((a:ℂ) • z) ((a:ℂ) • X) =
      schurFlagUnitaryComplementDetWeight u z X := by
  unfold schurFlagUnitaryComplementDetWeight
  rw [Matrix.mul_smul,Matrix.smul_mul]
  have h : ((a:ℂ) • (u.valᴴ*X*u.val)).toBlocks₂₂=(a:ℂ) • (u.valᴴ*X*u.val).toBlocks₂₂ := rfl
  dsimp only
  rw [h]
  apply congrArg ENNReal.ofReal
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.smul_apply,show ((a:ℂ) • z i) • (1:Matrix (Fin m) (Fin m) ℂ) =
      (a:ℂ) • (z i • (1:Matrix (Fin m) (Fin m) ℂ)) from (smul_smul (a:ℂ) (z i) _).symm,
    ← smul_sub,Matrix.det_smul,norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]

private theorem measurePreserving_schurFlagRegressionSample_rotate {k m : ℕ}
    (S : R[k,m]→R[k,m]→Prop) [DecidableRel S] (q : SchurFlagSupportedPivots (k:=k) S)
    (σ : ℝ≥0) (a : Circle) :
    MeasurePreserving (fun x : SchurFlagSplitRows S q ↦ (a:ℂ) • x)
      (schurFlagRegressionSampleLaw S q σ) (schurFlagRegressionSampleLaw S q σ) := by
  have ha : ‖(a:ℂ)‖₊=1 := Subtype.ext (Circle.norm_coe a)
  let f (z : ℂ) := z*(a:ℂ)
  have hf : MeasurePreserving f (circularGaussian σ) (circularGaussian σ) :=
    ⟨(continuous_id.mul_const (a:ℂ)).measurable,circularGaussian_map_mul_unit σ (a:ℂ) ha⟩
  have hf' : MeasurePreserving (fun z : ℂ ↦ (a:ℂ)*z) (circularGaussian σ) (circularGaussian σ) :=
    hf.congr (continuous_const.mul continuous_id).measurable (ae_of_all _ fun _ ↦ mul_comm _ _)
  unfold schurFlagRegressionSampleLaw
  exact measurePreserving_pi _ _ fun r ↦ measurePreserving_pi _ _ fun _ ↦ hf' 

private theorem crossoverSpatialFiniteHaarResponse_zero_eq {k m W L : ℕ}
    (d : R[k,m]≃Site W L) (q : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (σ : ℝ≥0) (u : ComplexUnitary R[k,m]) (z : Fin k→ℂ) (v : FlagLowerEntry k→ℂ) :
    let S := schurFlagReindexedRingSupport d
    let Q := schurFlagUnitaryColumns u
    let A := schurFlagUpperOfSpectral z v
    crossoverSpatialFiniteHaarResponse d q σ 0 u z v =
      schurFlagRingSpatialConstraintDensity d q σ Q (fun _ ↦ A) *
        ∫⁻ x,schurFlagUnitaryComplementDetWeight u z
          (schurFlagSpatialRegressionMatrix S q Q (schurFlagRingSpatialRowTargets d Q (fun _ ↦ A)) x)
          ∂schurFlagRegressionSampleLaw S q σ := by
  dsimp only
  have h : schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z v) (0 : Fin L→ℂ) =
      fun _ ↦ schurFlagUpperOfSpectral z v := by
    funext i
    rw [schurFlagRingShiftedSpectralMatrices,Pi.zero_apply,zero_smul,sub_zero]
  simp only [crossoverSpatialFiniteHaarResponse,Pi.zero_apply,Matrix.diagonal_zero,add_zero]
  rw [h]

private theorem schurFlagRingSpatialRowTargets_smul {k m W L : ℕ} (d : R[k,m]≃Site W L)
    (Q : Matrix R[k,m] (Fin k) ℂ) (A : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) :
    schurFlagRingSpatialRowTargets d Q (fun _ ↦ c • A)=
      c • schurFlagRingSpatialRowTargets d Q (fun _ ↦ A) := by
  funext r
  unfold schurFlagRingSpatialRowTargets
  rw [Matrix.mul_smul]

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
theorem crossoverSpatialFiniteHaarResponse_rotate {k m W L : ℕ}
    (d : R[k,m]≃Site W L) (q : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (σ : ℝ≥0) (a : Circle) (u : ComplexUnitary R[k,m]) (z : Fin k→ℂ) (v : FlagLowerEntry k→ℂ) :
    crossoverSpatialFiniteHaarResponse d q σ 0 u ((a:ℂ) • z) ((a:ℂ) • v) =
      crossoverSpatialFiniteHaarResponse d q σ 0 u z v := by
  let S := schurFlagReindexedRingSupport d
  let Q := schurFlagUnitaryColumns u
  let A := schurFlagUpperOfSpectral z v
  let c := schurFlagRingSpatialRowTargets d Q (fun _ ↦ A)
  let D := schurFlagRingSpatialConstraintDensity d q σ Q (fun _ ↦ A)
  let μ := schurFlagRegressionSampleLaw S q σ
  have hD : schurFlagRingSpatialConstraintDensity d q σ Q (fun _ ↦ (a:ℂ) • A) = D := by
    unfold D schurFlagRingSpatialConstraintDensity
    apply Finset.prod_congr rfl
    intro r _
    rw [Matrix.mul_smul]
    exact gaussianConstraintRowDensity_rotate σ (schurFlagSplitConstraint S q Q r) ((Q*A) r) a
  let g (x : SchurFlagSplitRows S q) := schurFlagUnitaryComplementDetWeight u ((a:ℂ) • z)
    (schurFlagSpatialRegressionMatrix S q Q ((a:ℂ) • c) x)
  let f (x : SchurFlagSplitRows S q) := schurFlagUnitaryComplementDetWeight u z
    (schurFlagSpatialRegressionMatrix S q Q c x)
  have hReg : Measurable (schurFlagSpatialRegressionMatrix S q Q ((a:ℂ) • c)) :=
    measurable_schurFlagSpatialRegressionMatrix S q Q ((a:ℂ) • c)
  let read (x : SchurFlagSplitRows S q) :
      (ComplexUnitary R[k,m]×(Fin k→ℂ))×Matrix R[k,m] R[k,m] ℂ :=
    ((u,(a:ℂ) • z),schurFlagSpatialRegressionMatrix S q Q ((a:ℂ) • c) x)
  have hRead : Measurable read := measurable_const.prodMk hReg
  have hfM : Measurable (fun p : (ComplexUnitary R[k,m]×(Fin k→ℂ))×Matrix R[k,m] R[k,m] ℂ ↦
      schurFlagUnitaryComplementDetWeight p.1.1 p.1.2 p.2) :=
    measurable_schurFlagUnitaryComplementDetWeight (k:=k) (m:=m)
  have hg' := hfM.comp hRead
  change Measurable g at hg'
  have hI : (∫⁻ x,g x ∂μ)=(∫⁻ x,f x ∂μ) := by
    calc
      _ = ∫⁻ x,g ((a:ℂ) • x) ∂μ := (measurePreserving_schurFlagRegressionSample_rotate S q σ a).lintegral_comp hg' |>.symm
      _ = _ := lintegral_congr fun x ↦ by
        unfold g f
        rw [schurFlagSpatialRegressionMatrix_rotate,schurFlagUnitaryComplementDetWeight_rotate]
  have hEq₁ : crossoverSpatialFiniteHaarResponse d q σ 0 u ((a:ℂ) • z) ((a:ℂ) • v)=D*(∫⁻ x,g x ∂μ) := by
    rw [crossoverSpatialFiniteHaarResponse_zero_eq,schurFlagUpperOfSpectral_smul]
    change schurFlagRingSpatialConstraintDensity d q σ Q (fun _ ↦ (a:ℂ) • A) *
      (∫⁻ x,schurFlagUnitaryComplementDetWeight u ((a:ℂ) • z)
        (schurFlagSpatialRegressionMatrix S q Q (schurFlagRingSpatialRowTargets d Q (fun _ ↦ (a:ℂ) • A)) x) ∂μ) = _
    rw [hD,schurFlagRingSpatialRowTargets_smul]
  have hEq₂ : crossoverSpatialFiniteHaarResponse d q σ 0 u z v=D*(∫⁻ x,f x ∂μ) :=
    crossoverSpatialFiniteHaarResponse_zero_eq d q σ u z v
  rw [hEq₁,hEq₂,hI]

private theorem measurePreserving_crossoverSpatialStrictMeasure_rotate (k : ℕ) (a : Circle) :
    MeasurePreserving (fun x : FlagLowerEntry (k+1)→ℂ ↦ (a:ℂ) • x)
      (crossoverSpatialStrictMeasure k) (crossoverSpatialStrictMeasure k) := by
  have h : MeasurePreserving (fun x : FlagLowerEntry (k+1)→ℂ ↦ (a:ℂ) • x) volume volume := by
    rw [volume_pi]
    exact measurePreserving_pi _ _ fun _ ↦ (rotation a).measurePreserving
  exact h.smul_measure _

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
theorem crossoverSpatialFiniteDividedHaarTest_one_rotate (k l m p : ℕ)
    (d : R[k+1,m]≃Site ((k+1)+p) (l+1)) (a : Circle) (z : Fin (k+1)→ℂ) :
    crossoverSpatialFiniteDividedHaarTest k l m p d ((a:ℂ) • z) 0 1 =
      crossoverSpatialFiniteDividedHaarTest k l m p d z 0 1 := by
  let W := (k+1)+p
  let c := crossoverSpatialMicroscopicScale l W
  let q := schurFlagRingPivots d (Nat.le_add_right (k+1) p)
  let σ := (6*(W:ℝ≥0))⁻¹
  let E := ComplexUnitary R[k+1,m] × (FlagLowerEntry (k+1)→ℂ)
  let ν := complexUnitaryHaar R[k+1,m]
  let g (p : E) := crossoverSpatialFiniteHaarResponse d q σ 0 p.1 ((a:ℂ) • (c • z)) (c • p.2)
  let read (p : E) : ComplexUnitary R[k+1,m]×((Fin (k+1)→ℂ)×(FlagLowerEntry (k+1)→ℂ)) :=
    (p.1,((a:ℂ) • (c • z),c • p.2))
  have hStrict : Measurable (fun p : E ↦ c • p.2) := measurable_snd.const_smul c
  have hRead : Measurable read := measurable_fst.prodMk (measurable_const.prodMk hStrict)
  have hg := (measurable_crossoverSpatialFiniteHaarResponse d q σ 0).comp hRead
  change Measurable g at hg
  have hm := (MeasurePreserving.id ν).prod (measurePreserving_crossoverSpatialStrictMeasure_rotate k a)
  have hI := (hm.lintegral_comp hg).symm
  have hComp (p : E) :
      g (Prod.map id (fun x ↦ (a:ℂ) • x) p) =
        crossoverSpatialFiniteHaarResponse d q σ 0 p.1 (c • z) (c • p.2) := by
    change crossoverSpatialFiniteHaarResponse d q σ 0 p.1 ((a:ℂ) • (c • z)) (c • ((a:ℂ) • p.2)) = _
    rw [smul_comm c (a:ℂ),crossoverSpatialFiniteHaarResponse_rotate]
  simp_rw [hComp] at hI
  unfold crossoverSpatialFiniteDividedHaarTest
  simp only [Pi.zero_apply,mul_zero,Pi.one_apply,mul_one]
  have hZ : (fun i ↦ c*((a:ℂ) • z) i)=(a:ℂ) • (c • z) := by
    funext i
    simp [Pi.smul_apply,smul_eq_mul,mul_left_comm]
  rw [hZ]
  exact congrArg (fun x : ℝ≥0∞ ↦
    (ENNReal.ofReal (schurFlagReferenceVolumeFactor (W*(l+1)) (k+1)) *
      (ENNReal.ofReal ((((W*(l+1):ℕ):ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1))))⁻¹*x).toReal /
      ginibreMicroscopicDividedScale (k+1) (W*(l+1))) hI

end NHBandPoisson
