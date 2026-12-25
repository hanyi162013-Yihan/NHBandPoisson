module

public import NHBandPoisson.CrossoverArcNoncentralSchurLikelihood
public import NHBandPoisson.CrossoverArcOrdinarySchurLikelihood

/-! The ordinary Schur Palm fibre with the physical Gaussian
likelihood is the spatially constrained Schur fibre after translation. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "I" => Site (1+k) (l+1)
variable (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q
local notation "γ" => ((6*(((1+k:ℕ):ℝ≥0)))⁻¹)

theorem schurFlagSplitAmbientNoise_splitRowsMatrix (y : Y) :
    schurFlagSplitAmbientNoise S q (schurFlagSplitRowsMatrix S q y)=y := by
  funext i j
  let e := schurFlagSupportedRowEquiv S q i
  change schurFlagSplitRowsMatrix S q y i (e j).val=y i j
  rw [congrFun (schurFlagSplitRowsMatrix_eq_rowInsertion S q y i) (e j).val,Matrix.mulVec,dotProduct,
    Finset.sum_eq_single j]
  · simp [schurFlagRowInsertion,e]
  · intro t _ ht
    have h : (e j).val≠(e t).val := fun h ↦ ht (e.injective (Subtype.ext h.symm))
    simp [schurFlagRowInsertion,e,h]
  · simp

theorem crossoverArcSchurSpatialPinDensity_const (a : ℂ) (u : U) :
    crossoverArcSchurSpatialPinDensity d q γ (fun _ ↦ a) u=crossoverRankOnePinConstraint d q a u := by
  let Q : Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns u
  let A : Matrix (Fin 1) (Fin 1) ℂ := schurFlagUpperOfSpectral (fun _ ↦ a) 0
  have hRow (i : R) : (Q*A) i=a • Q i := by
    funext j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simp [A,Matrix.mul_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  unfold crossoverArcSchurSpatialPinDensity crossoverRankOnePinConstraint schurFlagRowConstraintDensity
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg (gaussianConstraintRowDensity γ (schurFlagSplitConstraint S q Q i)) (hRow i).symm

set_option maxHeartbeats 2200000 in
theorem lintegral_crossoverArcOrdinarySchurPin_eq_spatial
    (a : ℂ) (u : U) (δ : I→ℂ)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0)
    (F : Matrix R R ℂ→ℝ≥0∞) (hF : Measurable F) :
    let μ := schurFlagRegressionSampleLaw S q γ
    let Z (x : Y) := crossoverRankOneRegressedMatrix d q a u x
    let Δ (i : R) := -δ (d i)
    (∫⁻ x,crossoverRankOnePinConstraint d q a u*
      (crossoverArcOrdinaryPinLikelihood δ ((Z x).submatrix d.symm d.symm)*
        F (Z x+Matrix.diagonal Δ)) ∂μ)=
      crossoverArcSchurSpatialPinDensity d q γ (fun i ↦ a+Δ i) u*
        ∫⁻ x,F (crossoverRankOneSpatialRegressedMatrix d q (fun i ↦ a+Δ i) u x) ∂μ := by
  intro μ Z Δ
  have hγ : 0<γ := by positivity
  have ht := lintegral_crossoverArcSchurSpatial_noncentralShift d q hγ (fun _ ↦ a) Δ u hu F hF
  have hD := crossoverArcSchurSpatialPinDensity_const d q a u
  have hOld (x : Y) : Z x=crossoverRankOneSpatialRegressedMatrix d q (fun _ ↦ a) u x :=
    (crossoverRankOneSpatialRegressedMatrix_const d q a u x).symm
  have hLikelihood (x : Y) : crossoverArcOrdinaryPinLikelihood δ ((Z x).submatrix d.symm d.symm)=
      schurFlagRegressionShiftLikelihood S q γ (schurFlagSplitAmbientNoise S q (Matrix.diagonal Δ))
        (crossoverRankOneSpatialRows d q (fun _ ↦ a) u x) := by
    rw [crossoverArcOrdinaryPinLikelihood_eq_schurSplit d q δ (Z x),hOld]
    change schurFlagRegressionShiftLikelihood S q γ (schurFlagSplitAmbientNoise S q (Matrix.diagonal Δ))
      (schurFlagSplitAmbientNoise S q (schurFlagSplitRowsMatrix S q
        (crossoverRankOneSpatialRows d q (fun _ ↦ a) u x)))=_
    rw [schurFlagSplitAmbientNoise_splitRowsMatrix]
  refine (lintegral_congr (fun x ↦ ?_)).trans ht
  rw [← hD,hLikelihood,hOld]

end NHBandPoisson
