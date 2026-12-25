module

public import NHBandPoisson.CrossoverArcOrdinarySchurPalm
public import NHBandPoisson.CrossoverArcSchurPinTransport

/-! A diagonally tilted ordinary Palm root sum is an exact spatial
Schur integral. The test retains the recovered original matrix. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

set_option maxHeartbeats 4600000 in
theorem lintegral_crossoverArcOrdinaryRootSum_with_diagLikelihood_eq_spatialSchur
    {l k m n : ℕ} (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    {ε : ℂ} (hε : ε≠0) (δ : ℂ→Site (1+k) (l+1)→ℂ)
    (hδ : ∀ i,Measurable (fun u ↦ δ u i))
    (F : BandMatrix (1+k) (l+1) × ℂ→ℝ≥0∞) (hF : Measurable F) :
    let d := schurFlagRingLayout h hm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    let Δ (z : ℂ) (i : Fin 1⊕Fin m) := δ z (d i)
    let b (a : ℂ) (i : Fin 1⊕Fin m) := a-Δ (a/ε) i
    let recover (a : ℂ) (Y : Matrix (Fin 1⊕Fin m) (Fin 1⊕Fin m) ℂ) := Y+Matrix.diagonal (Δ (a/ε))
    (∫⁻ X,(∑' z : crossoverArcSimpleRoots (crossoverArcOrdinaryPencil ε X),
      crossoverArcOrdinaryPinLikelihood (δ z) X*F (X,z)) ∂matrixLaw (1+k) (l+1))=
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
        ∫⁻ a : ℂ,∫⁻ u : ComplexUnitary (Fin 1⊕Fin m),crossoverArcSchurSpatialPinDensity d q γ (b a) u*
          ∫⁻ x,
            let Z := recover a (crossoverRankOneSpatialRegressedMatrix d q (b a) u x)
            ENNReal.ofReal (‖((schurFlagComplementColumns u)ᴴ*Z*schurFlagComplementColumns u-
              a • (1:Matrix (Fin m) (Fin m) ℂ)).det‖^2)*
              F (Z.submatrix d.symm d.symm,a/ε)
            ∂schurFlagRegressionSampleLaw S q γ
          ∂complexUnitaryHaar (Fin 1⊕Fin m) := by
  intro d S q γ Δ b recover
  let R := Fin 1⊕Fin m
  let U := ComplexUnitary R
  let Y := SchurFlagSplitRows S q
  let M := BandMatrix (1+k) (l+1)
  let G (x : M × ℂ) := crossoverArcOrdinaryPinLikelihood (δ x.2) x.1*F x
  have hG : Measurable G :=
    (measurable_crossoverArcOrdinaryPinLikelihood (fun x : M × ℂ ↦ δ x.2)
      Prod.fst (fun i ↦ (hδ i).comp measurable_snd) measurable_fst).mul hF
  have hStart := lintegral_crossoverArcOrdinaryRootSum_eq_rankOneSchurPalm h hm hε G hG
  refine hStart.trans ?_
  apply congrArg (fun y : ℝ≥0∞ ↦ ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*y)
  apply lintegral_congr
  intro a
  apply lintegral_congr_ae
  filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S q)] with u hu
  let ν := schurFlagRegressionSampleLaw S q γ
  let z := a/ε
  let Z (x : Y) := crossoverRankOneRegressedMatrix d q a u x
  let T := Matrix.diagonal (Δ z)
  let P (X : Matrix R R ℂ) := ((schurFlagComplementColumns u)ᴴ*X*schurFlagComplementColumns u-
    a • (1:Matrix (Fin m) (Fin m) ℂ)).det
  let H (X : Matrix R R ℂ) := ENNReal.ofReal (‖P (X+T)‖^2)*
    F ((X+T).submatrix d.symm d.symm,z)
  have hCp : Continuous (fun X : Matrix R R ℂ ↦
      (schurFlagComplementColumns u)ᴴ*X*schurFlagComplementColumns u) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hPc : Continuous P := (hCp.sub continuous_const).matrix_det
  have hAdd : Continuous (fun X : Matrix R R ℂ ↦ X+T) := continuous_id.add continuous_const
  have hHF : Measurable (fun X : Matrix R R ℂ ↦ F ((X+T).submatrix d.symm d.symm,z)) :=
    hF.comp (((hAdd.matrix_submatrix _ _).prodMk continuous_const).measurable)
  have hH : Measurable H := (((hPc.comp hAdd).norm.pow 2).measurable.ennreal_ofReal).mul hHF
  have hp := lintegral_crossoverArcOrdinarySchurPin_eq_spatial d q a u (δ z) hu H hH
  dsimp only at hp
  have hZ (x : Y) : H (Z x+Matrix.diagonal (fun i : R ↦ -δ z (d i)))=
      ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a (u,x)‖^2)*F ((Z x).submatrix d.symm d.symm,z) := by
    have hT : Matrix.diagonal (fun i : R ↦ -δ z (d i))=-T := by
      unfold T Δ
      rw [Matrix.diagonal_neg]
    unfold H
    rw [hT,← sub_eq_add_neg,sub_add_cancel]
    rfl
  have hP (x : Y) : crossoverRankOnePinnedDet d q a a (u,x)=P (Z x) := rfl
  have hM : Measurable (fun y : Y ↦ ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a (u,y)‖^2)*
      G ((Z y).submatrix d.symm d.symm,z)) := by
    simp only [hP]
    have hZmeas : Measurable Z := measurable_crossoverRankOneRegressedMatrix_fixedFrame d q a u
    have hS : Measurable (fun y : Y ↦ ((Z y).submatrix d.symm d.symm,z)) :=
      ((continuous_id.matrix_submatrix d.symm d.symm).measurable.comp hZmeas).prodMk
      (measurable_const (a:=z))
    exact ((hPc.measurable.comp hZmeas).norm.pow_const 2).ennreal_ofReal.mul
      (hG.comp hS)
  change crossoverRankOnePinConstraint d q a u*
      (∫⁻ y,ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a (u,y)‖^2)*
        G ((Z y).submatrix d.symm d.symm,z) ∂ν)=_
  rw [← lintegral_const_mul _ hM]
  refine (lintegral_congr (fun x ↦ ?_)).trans hp
  rw [hZ]
  unfold G
  ac_rfl

end NHBandPoisson
