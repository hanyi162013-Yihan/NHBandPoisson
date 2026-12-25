module

public import NHBandPoisson.CrossoverArcNoncentralRowLikelihood
public import NHBandPoisson.CrossoverArcSchurFixedFrame
public import NHBandPoisson.CrossoverRankOneProjectedSpatialLikelihood

/-! In a rank-one Schur fibre, the Gaussian likelihood for a
diagonal matrix shift changes only the spatial pin constraints. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q

def crossoverArcSchurSpatialPinDensity (σ : ℝ≥0) (a : R→ℂ) (u : U) : ℝ≥0∞ :=
  ∏ i : R,gaussianConstraintRowDensity σ (schurFlagSplitConstraint S q (schurFlagUnitaryColumns u) i)
    (a i • (schurFlagUnitaryColumns u) i)

set_option maxHeartbeats 5600000 in
theorem lintegral_crossoverArcSchurSpatial_noncentralShift
    {σ : ℝ≥0} (hσ : 0<σ) (a δ : R→ℂ) (u : U)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0)
    (F : Matrix R R ℂ→ℝ≥0∞) (hF : Measurable F) :
    let μ := schurFlagRegressionSampleLaw S q σ
    let y := schurFlagSplitAmbientNoise S q (Matrix.diagonal δ)
    (∫⁻ x,crossoverArcSchurSpatialPinDensity d q σ a u *
      (schurFlagRegressionShiftLikelihood S q σ y (crossoverRankOneSpatialRows d q a u x) *
        F (crossoverRankOneSpatialRegressedMatrix d q a u x+Matrix.diagonal δ)) ∂μ) =
      crossoverArcSchurSpatialPinDensity d q σ (a+δ) u *
        ∫⁻ x,F (crossoverRankOneSpatialRegressedMatrix d q (a+δ) u x) ∂μ := by
  intro μ y
  let Q : Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns u
  let C (i : R) := schurFlagSplitConstraint S q Q i
  let P := crossoverRankOneSpatialRows d q (fun _ ↦ 0) u
  let D (b : R→ℂ) := crossoverArcSchurSpatialPinDensity d q σ b u
  let L := schurFlagRegressionShiftLikelihood S q σ
  let G (x : Y) := F (crossoverRankOneSpatialRegressedMatrix d q (a+δ) u x)
  have hGram (i : R) : (C i*(C i)ᴴ).det≠0 :=
    schurFlagSplitConstraint_gram_ne_zero S q Q i (hu i)
  have hP (x : Y) (i : R) : P x i=x i-gaussianConstraintLift (C i) (C i *ᵥ x i) := by
    simp only [P,crossoverRankOneSpatialRows,C,Q,zero_smul,gaussianConstraintLift,
      Matrix.mulVec_zero,add_zero]
  have hKer (x : Y) (i : R) : C i *ᵥ P x i=0 := by
    rw [hP,Matrix.mulVec_sub,gaussianConstraintLift_right_inverse _ (hGram i),sub_self]
  have hFix : P (P y)=P y := by
    funext i
    rw [hP (P y),hKer]
    simp only [gaussianConstraintLift,Matrix.mulVec_zero,sub_zero]
  have hAdd (x z : Y) : P (x+z)=P x+P z := by
    funext i
    simp only [hP,Pi.add_apply,gaussianConstraintLift,Matrix.mulVec_add]
    abel
  have hy : schurFlagSplitRowsMatrix S q y=Matrix.diagonal δ := by
    apply schurFlagSplitRowsMatrix_ambientNoise
    intro i j hij
    apply Matrix.diagonal_apply_ne
    rintro rfl
    exact hij (Or.inl rfl)
  have hCy (i : R) : C i *ᵥ y i=δ i • Q i := by
    rw [← schurFlagSplitRowsMatrix_mul,hy]
    funext j
    rw [Matrix.diagonal_mul]
    rfl
  have hRows (b : R→ℂ) (x : Y) (i : R) :
      crossoverRankOneSpatialRows d q b u x i=P x i+gaussianConstraintLift (C i) (b i • Q i) := by
    rw [hP]
    rfl
  have hMove (x : Y) : crossoverRankOneSpatialRows d q (a+δ) u (x+P y)=
      crossoverRankOneSpatialRows d q a u x+y := by
    funext i
    simp only [Pi.add_apply]
    rw [hRows,hRows,hAdd,hFix]
    simp only [Pi.add_apply,add_smul,gaussianConstraintLift,Matrix.mulVec_add]
    have hPy := hP y i
    rw [hCy] at hPy
    unfold gaussianConstraintLift at hPy
    rw [hPy]
    abel
  have hMoveMatrix (x : Y) : crossoverRankOneSpatialRegressedMatrix d q a u x+Matrix.diagonal δ=
      crossoverRankOneSpatialRegressedMatrix d q (a+δ) u (x+P y) := by
    unfold crossoverRankOneSpatialRegressedMatrix
    rw [hMove,schurFlagSplitRowsMatrix_add,hy]
  have hWeight (x : Y) : D a*L y (crossoverRankOneSpatialRows d q a u x)=
      D (a+δ)*L (P y) x := by
    unfold D L crossoverArcSchurSpatialPinDensity schurFlagRegressionShiftLikelihood
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h := gaussianConstraintRowDensity_mul_noncentralProjectedShift σ (C i)
      (hGram i) (a i • Q i) (y i) (P x i) (hKer x i)
    dsimp only at h
    rw [hCy,← add_smul] at h
    have hProj := prod_circularGaussianShiftLikelihood_eq_projected σ (C i)
      (hGram i) (P y i) (x i) (hKer y i)
    change (∏ j,circularGaussianShiftLikelihood σ (P y i j) (x i j))=
      ∏ j,circularGaussianShiftLikelihood σ (P y i j) ((x i-gaussianConstraintLift (C i) (C i *ᵥ x i)) j) at hProj
    rw [← hP x i] at hProj
    change gaussianConstraintRowDensity σ (C i) (a i • Q i)*
      (∏ j,circularGaussianShiftLikelihood σ (y i j) (crossoverRankOneSpatialRows d q a u x i j))=
      gaussianConstraintRowDensity σ (C i) ((a i+δ i) • Q i)*
        (∏ j,circularGaussianShiftLikelihood σ (P y i j) (x i j))
    rw [hRows,hProj,hP y i,hCy]
    exact h
  have hZM : Measurable (crossoverRankOneSpatialRegressedMatrix d q (a+δ) u) :=
    measurable_crossoverRankOneSpatialRegressedMatrix_fixedFrame d q (a+δ) u
  have hG : Measurable G := hF.comp hZM
  have hT : Measurable (fun x : Y ↦ x+P y) := measurable_id.add measurable_const
  have hT' : Measurable (fun x : Y ↦ x-P y) := measurable_id.sub measurable_const
  have hLik : Measurable (L (P y)) := measurable_schurFlagRegressionShiftLikelihood S q σ (P y)
  have hGShift : Measurable (fun x : Y ↦ G (x+P y)) := hG.comp hT
  have hTranslate : (∫⁻ x,L (P y) x*G (x+P y) ∂μ)=∫⁻ x,G x ∂μ := by
    have hMap := map_schurFlagRegressionSampleLaw_sub_eq_withDensity S q hσ (P y)
    change μ.map (fun x : Y ↦ x-P y)=μ.withDensity (L (P y)) at hMap
    change (∫⁻ x,(L (P y)*(fun z : Y ↦ G (z+P y))) x ∂μ)=_
    rw [← lintegral_withDensity_eq_lintegral_mul μ hLik hGShift,← hMap,lintegral_map hGShift hT']
    apply lintegral_congr
    intro x
    rw [sub_add_cancel]
  calc
    _ = ∫⁻ x,D (a+δ)*(L (P y) x*G (x+P y)) ∂μ := by
      apply lintegral_congr
      intro x
      change D a*(L y (crossoverRankOneSpatialRows d q a u x)*
        F (crossoverRankOneSpatialRegressedMatrix d q a u x+Matrix.diagonal δ))=_
      rw [← mul_assoc,hWeight,hMoveMatrix,mul_assoc]
    _ = _ := by
      have hMeas : Measurable (fun x : Y ↦ L (P y) x*G (x+P y)) := hLik.mul hGShift
      rw [lintegral_const_mul _ hMeas,hTranslate]

end NHBandPoisson
